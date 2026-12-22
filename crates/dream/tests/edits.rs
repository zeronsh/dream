use dream_base::par::par_for;
use dream_interp::rng::Rng;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::Once;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

type Sources = Vec<(String, String)>;

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

fn fresh(name: &str) -> PathBuf {
    static LIBRARY_IS_KEPT: Once = Once::new();
    LIBRARY_IS_KEPT.call_once(|| {
        let program = repository().join("bench/programs/nqueens.dream");
        assert!(command(Path::new(COMPILER), &repository(), &["check", program.to_str().unwrap()]).output().unwrap().status.success());
    });
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn files_in(directory: &str) -> Vec<PathBuf> {
    let entries = std::fs::read_dir(repository().join(directory)).unwrap();
    let mut files: Vec<_> = entries.map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "dream")).collect();
    files.sort();
    files
}

fn several_modules() -> Sources {
    files_in("tests/edit").iter().map(|p| (p.file_name().unwrap().to_str().unwrap().to_owned(), std::fs::read_to_string(p).unwrap())).collect()
}

fn corpus() -> Vec<Sources> {
    let single = ["tests/prove", "tests/run", "examples"].into_iter().flat_map(files_in);
    single.map(|p| vec![("main.dream".to_owned(), std::fs::read_to_string(p).unwrap())]).collect()
}

fn save(dir: &Path, sources: &Sources) {
    for (name, text) in sources {
        let path = dir.join(name);
        if std::fs::read_to_string(&path).ok().as_ref() != Some(text) {
            std::fs::write(path, text).unwrap();
        }
    }
}

fn words(text: &str) -> Vec<(usize, usize)> {
    let mut out = vec![];
    let mut at = 0;
    while at < text.len() {
        let is_word = |c: char| c.is_alphanumeric() || c == '_';
        let len = match text[at..].find(|c: char| !is_word(c)).unwrap_or(text.len() - at) {
            0 => ["<=", ">=", "==", "!=", "&&", "||"].iter().find(|o| text[at..].starts_with(**o)).map_or(text[at..].chars().next().unwrap().len_utf8(), |o| o.len()),
            n => n,
        };
        out.push((at, at + len));
        at += len;
    }
    out
}

fn replacement(r: &mut Rng, word: &str) -> Option<String> {
    const FAMILIES: [&[&str]; 8] = [
        &["<", "<=", ">", ">="],
        &["==", "!=", "<="],
        &["+", "-", "*", "/"],
        &["&&", "||"],
        &["true", "false"],
        &["u32", "i64", "u64", "i32", "usize", "u8"],
        &["Eq", "Ord", "Debug", "Clone"],
        &["ghost", "pub"],
    ];
    if word.bytes().all(|b| b.is_ascii_digit()) {
        let n: u64 = word.parse().ok()?;
        return Some([n.wrapping_add(1), n.saturating_sub(1), 0, 1, n.wrapping_mul(2), 1000][r.below(6)].to_string());
    }
    let family = FAMILIES.iter().find(|f| f.contains(&word))?;
    Some(family[r.below(family.len())].to_owned())
}

fn item_starts(lines: &[&str]) -> Vec<usize> {
    (0..lines.len()).filter(|i| (*i == 0 || lines[i - 1].is_empty()) && lines[*i].starts_with(|c: char| c.is_alphabetic() || c == '@')).collect()
}

fn edit(r: &mut Rng, text: &str) -> String {
    let lines: Vec<&str> = text.split('\n').collect();
    let starts = item_starts(&lines);
    match r.below(10) {
        0..5 => {
            let changes: Vec<_> = words(text).into_iter().filter_map(|(lo, hi)| Some((lo, hi, replacement(r, &text[lo..hi])?))).filter(|(lo, hi, new)| text[*lo..*hi] != **new).collect();
            if changes.is_empty() {
                return text.to_owned();
            }
            let (lo, hi, new) = &changes[r.below(changes.len())];
            format!("{}{new}{}", &text[..*lo], &text[*hi..])
        }
        5 => {
            let claims: Vec<usize> = (0..lines.len()).filter(|i| ["requires", "ensures", "invariant", "assert", "@derive"].iter().any(|k| lines[*i].trim_start().starts_with(k))).collect();
            let gone = if claims.is_empty() { r.below(lines.len()) } else { claims[r.below(claims.len())] };
            lines.iter().enumerate().filter(|(i, _)| *i != gone).map(|(_, l)| *l).collect::<Vec<_>>().join("\n")
        }
        6 => format!("// {}\n{text}", r.below(1000)),
        7 if starts.len() > 1 => {
            let i = r.below(starts.len() - 1);
            let (a, b) = (starts[i], starts[i + 1]);
            let end = starts.get(i + 2).copied().unwrap_or(lines.len());
            [&lines[..a], &lines[b..end], &[""], &lines[a..b], &lines[end..]].concat().join("\n")
        }
        8 => {
            let n = r.below(1000);
            format!("fn unrelated_{n}(x: u32) -> u32\n    requires x < {n}\n{{\n    x + {n}\n}}\n\n{text}")
        }
        _ => {
            let indented: Vec<usize> = (0..lines.len()).filter(|i| lines[*i].starts_with("    ")).collect();
            if indented.is_empty() {
                return text.to_owned();
            }
            let i = indented[r.below(indented.len())];
            [&lines[..=i], &lines[i..]].concat().join("\n")
        }
    }
}

fn edit_signature(r: &mut Rng, text: &str) -> String {
    let words = words(text);
    let names: Vec<usize> = (0..words.len().saturating_sub(3)).filter(|i| &text[words[*i].0..words[*i].1] == "fn" && text[words[i + 3].0..].starts_with('(')).map(|i| i + 2).collect();
    if names.is_empty() {
        return edit(r, text);
    }
    let i = names[r.below(names.len())];
    let (name, open) = (words[i], words[i + 1].0);
    let Some(brace) = text[open..].find('{').map(|n| open + n) else { return edit(r, text) };
    let word = &text[name.0..name.1];
    match r.below(6) {
        0 => format!("{}\n    ensures {}\n{}", &text[..brace], ["true", "result == result", "false"][r.below(3)], &text[brace..]),
        1 => format!("{}\n    requires {}\n{}", &text[..brace], ["true", "1 < 2", "false"][r.below(3)], &text[brace..]),
        2 | 3 if !text[open..brace].contains("self") => {
            let mut out = String::new();
            for (k, (lo, hi)) in words.iter().enumerate() {
                let is_call = k > 0 && &text[*lo..*hi] == "(" && text[words[k - 1].0..words[k - 1].1] == *word && !text[..words[k - 1].0].ends_with('.');
                out.push_str(&text[*lo..*hi]);
                if is_call {
                    out.push_str(if *lo == open { "extra: u32" } else { "7" });
                    out.push_str(if text[*hi..].starts_with(')') { "" } else { ", " });
                }
            }
            out
        }
        _ => {
            let changes: Vec<_> = words[i..].iter().take_while(|w| w.0 < brace).filter_map(|(lo, hi)| Some((lo, hi, replacement(r, &text[*lo..*hi])?))).collect();
            if changes.is_empty() {
                return edit(r, text);
            }
            let (lo, hi, new) = &changes[r.below(changes.len())];
            format!("{}{new}{}", &text[..**lo], &text[**hi..])
        }
    }
}

fn edit_body(r: &mut Rng, text: &str) -> String {
    if r.chance(20) {
        return edit_signature(r, text);
    }
    let lines: Vec<&str> = text.split('\n').collect();
    let indented: Vec<usize> = (0..lines.len()).filter(|i| lines[*i].starts_with("    ")).collect();
    if indented.is_empty() || r.chance(10) {
        return edit(r, text);
    }
    let i = indented[r.below(indented.len())];
    let changes: Vec<_> = words(lines[i]).into_iter().filter_map(|(lo, hi)| Some((lo, hi, replacement(r, &lines[i][lo..hi])?))).collect();
    let line = match r.below(8) {
        0 => format!("{}\n    // {}", lines[i], r.below(100)),
        1 => format!("{}\n    let extra_{} = {}", lines[i], r.below(9), r.below(100)),
        2 => String::new(),
        3 => format!("{0}\n{0}", lines[i]),
        _ if changes.is_empty() => return edit(r, text),
        _ => {
            let (lo, hi, new) = &changes[r.below(changes.len())];
            format!("{}{new}{}", &lines[i][..*lo], &lines[i][*hi..])
        }
    };
    [&lines[..i], &[&line], &lines[i + 1..]].concat().join("\n")
}

struct Built {
    quick: bool,
    code: Option<i32>,
    diagnostics: String,
    program: Option<Vec<u8>>,
}

impl PartialEq for Built {
    fn eq(&self, o: &Built) -> bool {
        (self.code, &self.diagnostics, &self.program) == (o.code, &o.diagnostics, &o.program)
    }
}
impl Built {
    fn describe(&self) -> String {
        format!("exit code {:?}, program of {:?} bytes\n{}", self.code, self.program.as_ref().map(Vec::len), self.diagnostics)
    }
}

const COMPILER: &str = env!("CARGO_BIN_EXE_dream");

fn command(compiler: &Path, dir: &Path, args: &[&str]) -> Command {
    let mut c = Command::new(compiler);
    c.args(args).current_dir(dir).env("NO_COLOR", "1").env("DREAM_DIAGNOSTICS", "text").stdin(Stdio::null());
    c
}

fn build(dir: &Path, how: &[&str], cache: &str, output: &str) -> Built {
    build_with(Path::new(COMPILER), dir, how, cache, output)
}

fn build_with(compiler: &Path, dir: &Path, how: &[&str], cache: &str, output: &str) -> Built {
    let path = dir.join(output);
    let mut args = how.to_vec();
    args.extend(["main.dream", cache, "--time"]);
    if how[0] == "build" {
        args.extend(["-o", output]);
    }
    let Output { status, stderr, .. } = command(compiler, dir, &args).output().unwrap();
    let program = (how[0] == "build" && status.success()).then(|| std::fs::read(&path).unwrap_or_else(|e| panic!("{e}: {} after {args:?} succeeded\n{}", path.display(), String::from_utf8_lossy(&stderr))));
    let text = String::from_utf8(stderr).unwrap();
    let (table, rest) = text.find("phase  ").map_or(("", ""), |at| text[at..].split_at(text[at..].find("\ntotal").and_then(|t| Some(t + 1 + text[at + t + 1..].find('\n')? + 1)).unwrap()));
    let diagnostics = format!("{}{rest}", &text[..text.len() - table.len() - rest.len()]);
    Built { quick: table.contains("\ncompare "), code: status.code(), diagnostics, program }
}

const MODES: [&[&str]; 3] = [&["build", "--debug"], &["build", "--release", "--target=x86_64-linux"], &["check"]];

fn campaign(name: &str, cases: usize, steps: usize, modes: &[&[&str]], edit: impl Fn(&mut Rng, &str) -> String + Sync, start: impl Fn(usize) -> Sources + Sync) -> f64 {
    let number = |name: &str| std::env::var(name).ok().and_then(|v| v.parse::<usize>().ok());
    let (first, cases) = (number("DREAM_FUZZ_FROM").unwrap_or(0), number("DREAM_FUZZ").unwrap_or(cases));
    let root = fresh(name);
    let (accepted, rejected, quick) = (AtomicUsize::new(0), AtomicUsize::new(0), AtomicUsize::new(0));
    par_for(cases, 1, |case| {
        let seed = first + case;
        let dir = root.join(seed.to_string());
        std::fs::create_dir_all(&dir).unwrap();
        let mut r = Rng::new(seed as u64);
        let mut good = start(seed);
        for step in 0..steps {
            let mut now = good.clone();
            if step > 0 {
                for _ in 0..r.range(1, 2) {
                    let file = r.below(now.len());
                    now[file].1 = edit(&mut r, &now[file].1);
                }
            }
            save(&dir, &now);
            let how = r.pick(modes);
            let incremental = || build(&dir, how, "--cache=store", "program");
            let (clean, first) = std::thread::scope(|s| {
                let first = s.spawn(incremental);
                (build(&dir, how, "--no-cache", "clean"), first.join().unwrap())
            });
            let mut first = Some(first);
            for again in 0..1 + r.below(2) {
                let reused = first.take().unwrap_or_else(incremental);
                assert!(reused == clean, "{name}: case {seed}, step {step}, {how:?}, build {again} in {}\nincremental: {}\nclean: {}", dir.display(), reused.describe(), clean.describe());
                quick.fetch_add((again == 0 && reused.quick) as usize, Ordering::Relaxed);
            }
            let valid = clean.code == Some(0);
            if valid { &accepted } else { &rejected }.fetch_add(1, Ordering::Relaxed);
            if valid || clean.diagnostics.contains("E07") && r.chance(50) {
                good = now;
            }
        }
        std::fs::remove_dir_all(&dir).unwrap();
    });
    let (accepted, rejected) = (accepted.into_inner(), rejected.into_inner());
    assert!(accepted * 5 > rejected && rejected > 0, "{name}: {accepted} accepted, {rejected} rejected");
    quick.into_inner() as f64 / (accepted + rejected) as f64
}

struct Change {
    what: &'static str,
    source: &'static str,
    before: &'static str,
    after: &'static str,
}

const CHANGES: [Change; 14] = [
    Change { what: "whether a law is proven or only sampled", source: "@@law small {\n    any n: u32\n    n < 5\n}\n", before: "@sampled\n", after: "" },
    Change { what: "the body of a function that is looked into", source: "fn most() -> u32 { @@ }\nfn small() -> u32\n    ensures result <= 5\n{\n    most()\n}\n", before: "5", after: "6" },
    Change { what: "a promise of a function that is called", source: "fn next(n: u32) -> u32\n    requires n < 100\n    ensures @@\n{\n    var i = n\n    while i < n { i += 1 }\n    i\n}\nfn small() -> u32\n    ensures result <= 5\n{\n    next(5)\n}\n", before: "result == n", after: "true" },
    Change { what: "whether requirements are tested", source: "@@fn get(xs: [u32], i: usize) -> u32\n    requires i < xs.len\n{\n    xs[i]\n}\nfn any(xs: [u32], i: usize) -> u32 { get(xs, i) }\n", before: "@checked\n", after: "" },
    Change { what: "how many variants there are", source: "enum Shape { Dot, Line@@ }\nfn sides(s: Shape) -> u32\n    ensures result < 2\n{\n    if s is Dot { return 0 }\n    if s is Line { return 1 }\n    2\n}\n", before: "", after: ", Box" },
    Change { what: "whether an order is lawful", source: "struct V { a: u32, b: u32 }\nimpl Eq for V {\n    fn eq(self, o: V) -> bool { self.a == o.a }\n}\nimpl Ord for V {\n    fn cmp(self, o: V) -> Ordering { @@ }\n}\nfn chain(a: V, b: V, c: V)\n    requires a <= b && b <= c\n    ensures a <= c\n{\n}\nfn chained<T: Ord>(a: T, b: T, c: T)\n    requires a <= b && b <= c\n    ensures a <= c\n{\n}\n", before: "self.a.cmp(o.a)", after: "if self.a == o.a { Equal } else if self.a == 7 && o.a == 9 { Greater } else { self.a.cmp(o.a) }" },
    Change { what: "recursion through a function called by a callee", source: "ghost fn last(n: u32) -> u32 { @@ }\nghost fn between(n: u32) -> u32 { last(n) }\nghost fn first(n: u32) -> u32 { between(n) }\n", before: "n", after: "first(n)" },
    Change { what: "a cycle outside of a recursive function", source: "ghost fn last(n: u32) -> u32 { @@ }\nghost fn between(n: u32) -> u32 { last(n) }\nghost fn first(n: u32) -> u32 { if n == 0 { between(0) } else { first(n - 1) } }\n", before: "if n == 0 { 0 } else { first(n - 1) }", after: "first(n)" },
    Change { what: "whether a recursion ends", source: "ghost fn count(n: u32) -> u32 { if n == 0 { 0 } else { count(@@) } }\nlaw zero {\n    any n: u32\n    count(n) == 0\n}\nfn use_law(n: u32) {\n    assert count(n) == 0 by zero(n)\n}\n", before: "n - 1", after: "n" },
    Change { what: "the method an implementation takes from its trait", source: "trait Sized { fn size(self) -> u32 { 3 } }\nstruct S { n: u32 }\nimpl Sized for S {@@}\nfn measure<T: Sized>(t: T) -> u32 { t.size() }\nfn small(s: S) -> u32\n    ensures result <= 5\n{\n    measure(s)\n}\n", before: "", after: " fn size(self) -> u32 { 9 } " },
    Change { what: "the use of a law in its own proof", source: "law one {\n    any n: u32\n    n *% 0 == 0\n}\nlaw two {\n    any n: u32\n    @@\n}\nlaw three {\n    any n: u32\n    assert n +% 0 == n by two(n)\n    n == n\n}\n", before: "n +% 0 == n", after: "assert n == n by three(n)\n    n +% 0 == n" },
    Change { what: "whether calls give the same value twice", source: "fn deep(n: u32) -> u32 { @@ }\nfn between(n: u32) -> u32 {\n    var i = n\n    while i > 9 { i -= 1 }\n    deep(i)\n}\nfn same(n: u32) {\n    let a = between(n)\n    let b = between(n)\n    assert a == b\n}\n", before: "n", after: "std.intrinsics.black_box(n)" },
    Change { what: "whether a value is copied", source: "@derive(Eq, Clone)\nstruct Inner { a: @@ }\n@derive(Eq, Clone)\nstruct Outer { inner: Inner }\nfn two(o: Outer) -> Vec<Outer>\n    needs Alloc\n    ensures result[0] == result[1]\n{\n    [o.clone(); 2]\n}\n", before: "u32", after: "Vec<u32>" },
    Change { what: "the type of a field", source: "struct Table { len: @@ }\nfn read(t: Table, xs: [u32]) -> u32\n    requires xs.len > 255\n{\n    get(xs, t.len as usize)\n}\nfn get(xs: [u32], i: usize) -> u32\n    requires i < xs.len\n{\n    xs[i]\n}\n", before: "u8", after: "u16" },
];

#[test]
fn a_proof_is_only_reused_while_everything_it_rests_on_is_the_same() {
    let root = fresh("proofs-reused");
    par_for(CHANGES.len(), 1, |i| {
        let Change { what, source, before, after } = &CHANGES[i];
        let dir = root.join(i.to_string());
        std::fs::create_dir_all(&dir).unwrap();
        for how in [&["check"][..], &["build", "--release", "--target=x86_64-linux", "--all"]] {
            let clean = [before, after].map(|part| {
                save(&dir, &vec![("main.dream".into(), source.replace("@@", part) + "\nfn main() {}\n")]);
                build(&dir, how, "--no-cache", "clean")
            });
            assert!(clean[0] != clean[1], "{what}: nothing differs\n{}", clean[0].describe());
            for step in [0, 1, 0, 0, 1, 1, 0] {
                save(&dir, &vec![("main.dream".into(), source.replace("@@", [before, after][step]) + "\nfn main() {}\n")]);
                let reused = build(&dir, how, "--cache=store", "program");
                assert!(reused == clean[step], "{what}: {how:?}\nincremental: {}\nclean: {}", reused.describe(), clean[step].describe());
            }
        }
    });
    std::fs::remove_dir_all(&root).unwrap();
}

#[test]
fn builds_after_edits_of_several_modules_equal_clean_builds() {
    campaign("edits-modules", 32, 16, &MODES, edit, |_| several_modules());
}

#[test]
fn builds_after_edits_of_the_corpus_equal_clean_builds() {
    let corpus = corpus();
    campaign("edits-corpus", corpus.len(), 8, &MODES, edit, |i| corpus[i % corpus.len()].clone());
}

#[test]
fn debug_builds_after_edits_mostly_compile_what_changed_and_equal_clean_builds() {
    let corpus = corpus();
    let quick = campaign("edits-debug", 60, 20, &MODES[..1], edit_body, |i| if i % 6 == 0 { several_modules() } else { corpus[i * 7 % corpus.len()].clone() });
    assert!(quick > 0.3, "{quick}");
}

#[test]
fn optimized_builds_after_edits_mostly_compile_what_changed_and_equal_clean_builds() {
    let corpus = corpus();
    let quick = campaign("edits-optimized", 60, 12, &MODES[1..2], edit_body, |i| if i % 6 == 0 { several_modules() } else { corpus[i * 7 % corpus.len()].clone() });
    assert!(quick > 0.3, "{quick}");
}

#[test]
fn a_branch_taken_over_from_the_last_build_is_as_long_as_in_a_clean_one() {
    let dir = fresh("edits-branch");
    let start = "fn before(n: i64) -> i64 {\n    n\n}\n\nfn attempt<E>(tries: u32, f: fn(u32) -> u32 fails E) -> u32\n    fails E\n{\n    var i = 0\n    while i + 1 >= tries {\n        if try f(i) is Ok(v) { return v }\n        i += 1\n    }\n    f(i)?\n}\n\nstruct Nope {\n    at: u32\n}\n\nfn main()\n    needs Out\n{\n    let s = attempt(2, |i| { if i >= 3 { fail Nope { at: i } }; i }) catch { Nope { at } => at + 50 }\n    Out.println(\"{s} {before(1)}\")\n}\n";
    for text in [start.to_string(), start.replace("i += 1", "i -= 1"), start.replace("    n\n", "    n + 1\n"), start.to_string()] {
        save(&dir, &vec![("main.dream".into(), text)]);
        let (clean, reused) = (build(&dir, MODES[0], "--no-cache", "clean"), build(&dir, MODES[0], "--cache=store", "program"));
        assert!(clean.code == Some(0), "{}", clean.describe());
        assert!(reused == clean, "incremental: {}\nclean: {}", reused.describe(), clean.describe());
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn an_import_is_suggested_at_the_start_of_the_file_after_any_edit() {
    let dir = fresh("edits-import");
    let start = "struct P { x: i64 }\nfn turn(a: i64) -> i64 { a * 2 }\nfn step(p: P) -> i64 { p.x / 1 }\nfn main()\n    needs Out\n{\n    let p = P { x: 1 }\n    Out.println(\"{step(p)} {turn(3)}\")\n}\n";
    for how in MODES {
        for (text, wrong) in [(start.to_string(), false), (start.replace("p.x / 1", "p.x / 2").replace("    let p", "    again()\n    let p"), true)] {
            save(&dir, &vec![("main.dream".into(), text)]);
            let (reused, clean) = (build(&dir, how, "--cache=store", "program"), build(&dir, how, "--no-cache", "clean"));
            assert!(reused == clean, "{how:?}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            assert!(clean.diagnostics.contains("use std.sys.again\n") == wrong, "{}", clean.describe());
        }
    }
}

#[test]
fn whether_a_branch_is_on_one_line_does_not_depend_on_which_function_was_edited() {
    let dir = fresh("edits-line");
    let text = "fn attempt<E>(tries: u32, f: fn(u32) -> u32 fails E) -> u32\n    fails E\n{\n    var i = 0\n    while i + 1 >= tries {\n        if try f(i) is Ok(v) { return v }\n        i += 1\n    }\n    f(i)?\n}\nstruct Nope { at: u32 }\nfn main()\n    needs Out\n{\n".to_string();
    let main = "    let s = attempt(2, |i| { if i >= 3 { fail Nope { at: i } }; i }) catch { Nope { at } => at + 50 }\n    Out.println(\"{s}\")\n}\n";
    let start = text + &"    Out.println(\"some line between the function and its caller\")\n".repeat(6) + main;
    for text in [start.clone(), start.replace("i += 1", "i -= 1"), start] {
        save(&dir, &vec![("main.dream".into(), text)]);
        let (reused, clean) = (build(&dir, MODES[0], "--cache=store", "program"), build(&dir, MODES[0], "--no-cache", "clean"));
        assert!(clean.code == Some(0) && reused == clean, "incremental: {}\nclean: {}", reused.describe(), clean.describe());
    }
}

fn write_next(r: &mut Rng, dir: &Path, sources: &mut Sources) {
    let n = r.below(100_000);
    let text = &mut sources.iter_mut().find(|s| s.0 == "accounts.dream").unwrap().1;
    let old = text.find("\nfn added").unwrap_or(text.len());
    text.truncate(old);
    text.push_str(&format!("\nfn added(n: u32) -> u32\n    requires n < {n}\n    ensures result == n + 1\n{{\n    n + 1\n}}\npub fn uses_added() -> u32 {{ if {n} > 7 {{ added(7) }} else {{ 0 }} }}\n"));
    save(dir, sources);
}

#[test]
fn builds_that_share_a_store_and_builds_that_are_killed_disturb_no_other() {
    let root = fresh("edits-shared");
    let cache = format!("--cache={}", root.join("store").display());
    let shared_output = root.join("program");
    par_for(8, 1, |worker| {
        let mut r = Rng::new(worker as u64);
        let dir = root.join(worker.to_string());
        std::fs::create_dir_all(&dir).unwrap();
        let mut sources = several_modules();
        for step in 0..12 {
            write_next(&mut r, &dir, &mut sources);
            let how = MODES[worker % 2];
            let output = shared_output.to_str().unwrap();
            let mut args = how.to_vec();
            args.extend(["main.dream", &cache, "-o", output]);
            let mut killed = command(Path::new(COMPILER), &dir, &args).stderr(Stdio::null()).spawn().unwrap();
            std::thread::sleep(Duration::from_micros(r.below(60_000) as u64));
            let _ = killed.kill();
            killed.wait().unwrap();
            let clean = build(&dir, how, "--no-cache", "clean");
            let reused = build(&dir, how, &cache, "program");
            assert!(reused == clean && clean.code == Some(0), "worker {worker}, step {step}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
        }
    });
    std::fs::remove_dir_all(&root).unwrap();
}

#[test]
fn builds_that_write_the_same_program_leave_the_whole_result_of_one_of_them() {
    let dir = fresh("edits-same-output");
    save(&dir, &several_modules());
    let clean = [MODES[0], MODES[1]].map(|how| build(&dir, how, "--no-cache", "clean").program.unwrap());
    std::thread::sleep(Duration::from_millis(40));
    for round in 0..15 {
        std::thread::scope(|s| {
            for i in 0..6 {
                let dir = &dir;
                s.spawn(move || {
                    let mut args = MODES[i % 2].to_vec();
                    args.extend(["main.dream", "--cache=store", "-o", "program"]);
                    let run = command(Path::new(COMPILER), dir, &args).output().unwrap();
                    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
                });
            }
        });
        assert!(clean.contains(&std::fs::read(dir.join("program")).unwrap()), "round {round}: the program is a mix of two builds");
        for (how, clean) in MODES.iter().zip(&clean) {
            assert!(build(&dir, how, "--cache=store", "program").program.as_ref() == Some(clean), "round {round}: {how:?} kept the program of another build");
        }
        if round % 5 == 0 {
            std::fs::remove_file(dir.join("program")).unwrap();
        }
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn builds_with_a_damaged_store_equal_clean_builds() {
    let root = fresh("edits-damaged");
    par_for(8, 1, |worker| {
        let mut r = Rng::new(worker as u64);
        let dir = root.join(worker.to_string());
        std::fs::create_dir_all(&dir).unwrap();
        let mut sources = several_modules();
        for step in 0..16 {
            write_next(&mut r, &dir, &mut sources);
            let how = MODES[worker % 2];
            let clean = build(&dir, how, "--no-cache", "clean");
            for _ in 0..2 {
                let reused = build(&dir, how, "--cache=store", "program");
                assert!(reused == clean && clean.code == Some(0), "worker {worker}, step {step}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            }
            let store = dir.join("store/store");
            let mut bytes = std::fs::read(&store).unwrap();
            match r.below(3) {
                0 => bytes.truncate(r.below(bytes.len())),
                1 => {
                    for _ in 0..r.range(1, 40) {
                        let at = r.below(bytes.len());
                        bytes[at] ^= 1 << r.below(8);
                    }
                }
                _ => {
                    let (at, len) = (r.below(bytes.len()), r.below(5000));
                    let end = (at + len).min(bytes.len());
                    bytes[at..end].fill(r.next() as u8);
                }
            }
            std::fs::write(&store, bytes).unwrap();
        }
    });
    std::fs::remove_dir_all(&root).unwrap();
}

#[test]
fn another_compiler_takes_nothing_from_the_store() {
    let dir = fresh("edits-upgrade");
    save(&dir, &several_modules());
    let newer = dir.join("dream");
    assert!(Command::new("cp").arg(COMPILER).arg(&newer).status().unwrap().success());
    let checks = |compiler: &Path| {
        let run = command(compiler, &dir, &["check", "main.dream", "--cache=store", "--time"]).output().unwrap();
        let text = String::from_utf8(run.stderr).unwrap();
        let line = text.lines().find(|l| l.starts_with("prove")).unwrap_or_else(|| panic!("{text}")).to_owned();
        line.split_whitespace().nth(3).unwrap().parse::<usize>().unwrap()
    };
    let old = Path::new(COMPILER);
    let all = checks(old);
    assert!(all > 20 && checks(old) == 0);
    assert_eq!(checks(&newer), all);
    assert_eq!(checks(&newer), 0);
    let clean = build(&dir, MODES[1], "--no-cache", "clean");
    assert!(build(&dir, MODES[1], "--cache=store", "program") == clean);
    assert!(build_with(&newer, &dir, MODES[1], "--cache=store", "program") == clean);
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn only_what_an_edit_touches_is_proven_again() {
    let dir = fresh("edits-proven");
    let unit = |i: usize, extra: &str| format!("struct S{i} {{ a: u32, b: u32 }}\nfn make_{i}(n: u32) -> S{i}\n    requires n < 100\n    ensures result.a == n\n{{\n    S{i} {{ a: n, b: n + {i}{extra} }}\n}}\nfn use_{i}() -> u32 {{ make_{i}(7).a + 1 }}\n");
    let checks = |edit: &dyn Fn(usize) -> String| {
        let text: String = (0..200).map(edit).collect();
        save(&dir, &vec![("main.dream".into(), text + "fn main() {}\n")]);
        let run = command(Path::new(COMPILER), &dir, &["check", "main.dream", "--cache=store", "--time"]).output().unwrap();
        let text = String::from_utf8(run.stderr).unwrap();
        assert!(run.status.success(), "{text}");
        text.lines().find(|l| l.starts_with("prove")).unwrap().split_whitespace().nth(3).unwrap().parse::<usize>().unwrap()
    };
    let all = checks(&|i| unit(i, ""));
    assert!(all > 500, "{all}");
    assert_eq!(checks(&|i| unit(i, "")), 0);
    assert_eq!(checks(&|i| format!("// moved\n{}", unit(i, ""))), 0);
    assert!(checks(&|i| unit(i, if i == 50 { " + 1" } else { "" })) < 10);
    assert!(checks(&|i| unit(i, "").replace("fn make_60(n: u32)", "fn make_60(n: u32, m: u32)").replace("make_60(7)", "make_60(7, 1)")) < 10);
    assert!(checks(&|i| if i == 70 { format!("fn new() {{}}\n{}", unit(i, "")) } else { unit(i, "") }) < 10);
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn warnings_are_repeated_and_a_failed_build_keeps_the_proofs_that_held() {
    let dir = fresh("edits-kept");
    let source = |last: &str| (0..20).map(|i| format!("fn held_{i}(n: u32) -> u32\n    requires n < 9\n    ensures result == n + {i}\n{{\n    n + {i}\n}}\n")).collect::<String>() + last + "fn main() {\n    var unused = 1\n}\n";
    let run = |last: &str| {
        save(&dir, &vec![("main.dream".into(), source(last))]);
        std::thread::sleep(Duration::from_millis(40));
        let run = command(Path::new(COMPILER), &dir, &["build", "main.dream", "--cache=store", "--time", "-o", "program"]).output().unwrap();
        let text = String::from_utf8(run.stderr).unwrap();
        let line = text.lines().find(|l| l.starts_with("prove")).map(str::to_owned);
        let checks = line.map(|l| l.split_whitespace().nth(3).unwrap().parse::<usize>().unwrap());
        (run.status.success(), checks, text.contains("1 warning") && text.contains("unused"), text)
    };
    let (built, checks, warned, text) = run("fn wrong() -> u32\n    ensures result == 2\n{\n    1\n}\n");
    assert!(!built && checks.unwrap() >= 20 && warned, "{text}");
    let (built, checks, warned, text) = run("");
    assert!(built && checks.unwrap() < 5 && warned, "{text}");
    let (built, checks, warned, text) = run("");
    assert!(built && checks.is_none() && warned, "{text}");
    std::fs::remove_dir_all(&dir).unwrap();
}

const LIVELY: &str = "struct Pair { a: i64, b: i64 }

fn scale(x: i64) -> i64 {
    x *% 3
}

fn bounded(n: u32) -> u32
    requires n < 100
{
    n + 1
}

fn caller() -> u32 {
    bounded(7)
}

fn folded(xs: [i64]) -> i64 {
    xs.iter().map(|x| scale(x)).filter(|x| x % 2 == 1).fold(0, |a, x| a +% x)
}

fn two(make: fn(i64) -> Iter<i64>) -> i64 {
    var a = make(3)
    var b = make(100)
    a.next().unwrap() *% 1000 +% b.fold(0, |a, x| a +% x)
}

fn unused_result(p: Pair) -> i64 {
    var spare = 1
    p.a -% p.b
}

fn main()
    needs Out
{
    let xs = [1, 2, 3]
    Out.println(\"{two(|x| xs.iter().map(|j| x +% j))} {folded(xs)} {caller()}\")
    Out.println(\"{unused_result(Pair { a: 9, b: 4 })}\")
}
";

const SMALL_EDITS: [(&str, &str, &str); 13] = [
    ("a constant", "x *% 3", "x *% 5"),
    ("a line in front of closures", "    let xs = [1, 2, 3]\n", "    let more = |x: i64| x +% 1\n    let xs = [more(1), 2, 3]\n"),
    ("a comment in front of everything", "struct Pair", "// moved\n\nstruct Pair"),
    ("a comment in a body", "    xs.iter()", "    // folded\n    xs.iter()"),
    ("another operator in a closure", "b.fold(0, |a, x| a +% x)", "b.fold(0, |a, x| a ^ x)"),
    ("a type of a chain", "x % 2 == 1", "x > 2 && x < 9"),
    ("a call that was not there", "    p.a -% p.b", "    scale(p.a) -% p.b"),
    ("a parameter", "fn bounded(n: u32)", "fn bounded(n: u32, more: u32)"),
    ("a promise", "requires n < 100\n", "requires n < 100\n    ensures result == n + 1\n"),
    ("a requirement that does not hold", "requires n < 100", "requires n < 5"),
    ("a type that does not fit", "x *% 3", "x == 3"),
    ("a name to be imported at the top of the file", "    n + 1", "    again()\n    n + 1"),
    ("another warning", "    n + 1", "    var idle = 2\n    n + 1"),
];

#[test]
fn small_edits_take_over_the_last_build_and_equal_clean_builds() {
    small_edits("edits-small", MODES[0]);
}

#[test]
fn small_edits_take_over_the_last_optimized_build_and_equal_clean_builds() {
    small_edits("edits-small-optimized", MODES[1]);
}

fn small_edits(name: &str, how: &[&str]) {
    let root = fresh(name);
    let failing = ["a name to be imported at the top of the file", "a parameter", "a requirement that does not hold", "a type that does not fit"];
    save(&root, &vec![("main.dream".into(), "fn main() {}\n".into())]);
    build(&root, how, "--no-cache", "none");
    par_for(SMALL_EDITS.len(), 1, |i| {
        let (what, before, after) = SMALL_EDITS[i];
        let dir = root.join(i.to_string());
        std::fs::create_dir_all(&dir).unwrap();
        assert!(LIVELY.contains(before), "{what}");
        let edited = LIVELY.replacen(before, after, 1);
        let mut steps = vec![edited.clone(), LIVELY.to_owned(), edited.clone()];
        if what == "a parameter" {
            steps.push(edited.replace("bounded(7)", "bounded(7, 1)"));
        }
        save(&dir, &vec![("main.dream".into(), LIVELY.to_owned())]);
        let first = build(&dir, how, "--cache=store", "program");
        assert!(first == build(&dir, how, "--no-cache", "clean") && first.code == Some(0), "{what}: {}", first.describe());
        for (step, text) in steps.into_iter().enumerate() {
            save(&dir, &vec![("main.dream".into(), text)]);
            let clean = build(&dir, how, "--no-cache", "clean");
            let reused = build(&dir, how, "--cache=store", "program");
            assert!(reused == clean, "{what}, step {step}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            assert!(reused.quick || what == "a name to be imported at the top of the file", "{what}, step {step}: everything was compiled again");
            assert_eq!(clean.code == Some(0), step == 1 || step == 3 || !failing.contains(&what), "{what}, step {step}: {}", clean.describe());
        }
    });
    std::fs::remove_dir_all(&root).unwrap();
}

#[test]
fn a_damaged_state_is_not_used() {
    let dir = fresh("edits-state");
    let mut r = Rng::new(5);
    for round in 0..24 {
        save(&dir, &vec![("main.dream".into(), LIVELY.to_owned())]);
        build(&dir, MODES[0], "--cache=store", "program");
        let states: Vec<PathBuf> = std::fs::read_dir(dir.join("store")).unwrap().map(|e| e.unwrap().path()).filter(|p| p.to_str().unwrap().contains("/state-")).collect();
        assert!(!states.is_empty());
        for state in states {
            std::fs::File::open(&state).unwrap().lock_shared().unwrap();
            let mut bytes = std::fs::read(&state).unwrap();
            match round % 4 {
                0 => bytes.truncate(r.below(bytes.len())),
                1 => bytes.truncate(r.below(200)),
                2 => (0..r.range(1, 9)).for_each(|_| bytes[r.below(64)] ^= 1 << r.below(8)),
                _ => bytes.clear(),
            }
            std::fs::write(&state, bytes).unwrap();
        }
        save(&dir, &vec![("main.dream".into(), LIVELY.replace("x *% 3", &format!("x *% {}", round + 5)))]);
        let clean = build(&dir, MODES[0], "--no-cache", "clean");
        let reused = build(&dir, MODES[0], "--cache=store", "program");
        assert!(reused == clean && clean.code == Some(0), "round {round}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
        assert!(!reused.quick, "round {round}");
    }
    std::fs::remove_dir_all(&dir).unwrap();
}
