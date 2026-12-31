#[path = "common/states.rs"]
mod states;
#[path = "common/skipped.rs"]
mod told;
#[path = "common/patient.rs"]
mod patient;
#[path = "common/on_wine.rs"]
mod on_wine;

use dream_base::json::Json;
use dream_base::par::par_for;
use dream_interp::rng::Rng;
use states::{states_kept_for_the_user, wait_for_new_states, wait_until_nobody_writes};
use std::collections::HashSet;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::{LazyLock, Once};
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
        assert!(command(&COMPILER, &repository(), &["check", program.to_str().unwrap()]).output().unwrap().status.success());
    });
    let dir = std::env::var_os("DREAM_FUZZ_ROOT").map_or(env!("CARGO_TARGET_TMPDIR").into(), PathBuf::from).join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    states_kept_for_the_user(&dir).iter().for_each(|states| remove(states));
    dir
}

fn files_in(directory: &str) -> Vec<PathBuf> {
    let entries = std::fs::read_dir(repository().join(directory)).unwrap();
    let mut files: Vec<_> = entries.map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "dream")).collect();
    files.sort();
    files
}

fn modules_in(dir: &str) -> Sources {
    files_in(dir).iter().map(|p| (p.file_name().unwrap().to_str().unwrap().to_owned(), std::fs::read_to_string(p).unwrap())).collect()
}

fn several_modules() -> Sources {
    modules_in("tests/edit")
}

fn modules_with_the_same_names(with_macros: bool) -> Sources {
    let mut all = modules_in("tests/names");
    if !with_macros {
        all.retain(|s| !["made.dream", "making.dream"].contains(&&s.0[..]));
        all.iter_mut().filter(|s| s.0 == "main.dream").for_each(|s| s.1 = s.1.lines().filter(|l| !l.contains("made")).map(|l| format!("{l}\n")).collect());
    }
    all.extend(modules_in("tests/names/deep").into_iter().map(|(file, text)| (format!("deep/{file}"), text)));
    all
}

fn packages_with_the_same_names() -> Sources {
    const USES: [(&str, &[&str]); 6] = [("shapes", &[]), ("deep", &["shapes"]), ("hands", &["shapes", "deep"]), ("users", &["shapes", "deep", "hands"]), ("far", &["shapes", "deep", "hands"]), ("middle", &["far"])];
    let listed = |names: &[&str], at: &str| names.iter().map(|n| format!("{n} = {{ path = \"{at}{n}\" }}\n")).collect::<String>();
    let mut sources: Sources = vec![];
    for (file, text) in modules_with_the_same_names(false) {
        let package = file.split(['/', '.']).next().unwrap();
        sources.push(if package == "main" { (file, text) } else { (format!("{package}/src/{file}"), text) });
    }
    for (name, uses) in USES {
        let public = if name == "deep" { "public = [\"deep.shapes\"]\n" } else { "" };
        sources.push((format!("{name}/dream.toml"), format!("[package]\nname = \"{name}\"\nversion = \"1.0.0\"\n{public}\n[dependencies]\n{}", listed(uses, "../"))));
    }
    let all: Vec<&str> = USES.iter().map(|u| u.0).collect();
    sources.push(("dream.toml".into(), format!("[dependencies]\n{}", listed(&all, ""))));
    sources
}

fn a_program_with_packages() -> Sources {
    let (main, modules): (Sources, Sources) = several_modules().into_iter().partition(|s| s.0 == "main.dream");
    let mut sources = main;
    let mut listed = "[dependencies]\n".to_owned();
    for (file, text) in modules {
        let name = file.trim_end_matches(".dream");
        listed += &format!("{name} = {{ path = \"{name}\" }}\n");
        sources.push((format!("{name}/src/{file}"), text));
        sources.push((format!("{name}/dream.toml"), format!("[package]\nname = \"{name}\"\nversion = \"1.0.0\"\n")));
    }
    sources.push(("dream.toml".into(), listed + "html = \"0.1.0\"\n"));
    sources
}

fn corpus_files() -> Vec<PathBuf> {
    ["tests/prove", "tests/run", "examples", "tests/run/macros", "tests/run/attributes", "tests/foreign"].into_iter().flat_map(files_in).collect()
}

fn alone(p: &Path) -> Sources {
    vec![("main.dream".to_owned(), std::fs::read_to_string(p).unwrap())]
}

fn with_its_assumptions(dir: &Path, mut sources: Sources) -> Sources {
    let _ = std::fs::remove_file(dir.join("dream.assume"));
    save(dir, &sources);
    let checked = command(&COMPILER, dir, &["check", "--accept-assume", "--no-cache", "main.dream"]).output().unwrap();
    assert!(checked.status.success(), "{}", String::from_utf8_lossy(&checked.stderr));
    sources.push(("dream.assume".to_owned(), std::fs::read_to_string(dir.join("dream.assume")).unwrap_or_default()));
    sources
}

fn by_name(files: &[PathBuf], case: usize) -> Sources {
    let of_name = |p: &PathBuf| p.strip_prefix(repository()).unwrap().to_str().unwrap().bytes().fold(0xcbf2_9ce4_8422_2325, |h: u64, b| (h ^ b as u64).wrapping_mul(0x100_0000_01b3));
    let drawn = |p: &&PathBuf| Rng::new(of_name(p) ^ (case as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)).next();
    alone(files.iter().max_by_key(drawn).unwrap())
}

fn remove_others(dir: &Path, kept: &[PathBuf]) {
    for path in std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()) {
        if path.is_dir() && path.file_name().is_some_and(|n| n != "store") {
            remove_others(&path, kept);
        } else if path.extension().is_some_and(|e| e == "dream") && !kept.contains(&path) {
            std::fs::remove_file(path).unwrap();
        }
    }
}

fn save(dir: &Path, sources: &Sources) {
    remove_others(dir, &sources.iter().map(|s| dir.join(&s.0)).collect::<Vec<_>>());
    for (name, text) in sources {
        let path = dir.join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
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
    match r.below(9) {
        8 if text[open..brace].contains(" Alloc") => {
            let head = &text[open..brace];
            let new = if head.contains("shared Alloc") { head.replacen("shared Alloc", "Alloc", 1) } else { head.replacen(" Alloc", " shared Alloc", 1) };
            format!("{}{new}{}", &text[..open], &text[brace..])
        }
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
        4 | 5 => {
            let head = &text[open..brace];
            if let Some(at) = head.find(" from ") {
                let end = at + 6 + head[at + 6..].find([',', ')', ' ', '\n']).unwrap_or(0);
                return format!("{}{}", &text[..open + at], &text[open + end..]);
            }
            let params: Vec<&str> = head.split(['(', ',', ' ']).filter_map(|w| w.strip_suffix(':')).collect();
            let ends: Vec<usize> = head.match_indices([',', ')', '\n']).map(|m| open + m.0).collect();
            if params.is_empty() || ends.is_empty() {
                return edit(r, text);
            }
            let at = ends[r.below(ends.len())];
            format!("{} from {}{}", &text[..at], params[r.below(params.len())], &text[at..])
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

const WITHOUT_MACROS: usize = 29;
const NEW_ITEMS: [&str; 39] = [
    "foreign \"c\" {\n    @flags\n    enum Kind#: i32 { FIRST = #, SECOND }\n    struct Pair# { a: i32, b: Kind# }\n    union Either# { a: i32, b: f32 }\n    fn labs(a: i64) -> i64\n}",
    "foreign \"c\" {\n    enum Kind#: i64 { FIRST = 1, THIRD = # }\n    fn labs(a: i64) -> i64\n        needs ()\n}",
    "foreign struct Pair# { a: i64, b: i32 }",
    "fn pairs_#(p: Pair#) -> bool { p.b == Kind#.FIRST && labs(#) > 0 }",
    "fn new_#(a: u32) -> u32 { a +% # }",
    "pub fn new_#<T: Eq>(a: T, b: T) -> bool { a == b }",
    "struct New# { a: u32, b: New0 }",
    "@derive(Eq, Clone, Debug)\nstruct New# { a: u32 }",
    "@derive(Ord, Eq)\nenum New# { Left, Right(u32) }",
    "const NEW_#: u32 = #",
    "type New# = Vec<u32>",
    "trait New# {\n    fn new_#(self) -> u32\n}\nimpl New# for u32 {\n    fn new_#(self) -> u32 { self }\n}",
    "impl New# {\n    pub fn new_#(self) -> u32 { self.a }\n}",
    "impl Eq for New# {\n    fn eq(self, o: New#) -> bool { self.a == o.a }\n}",
    "test \"new #\" { assert # < 7 }",
    "law new_# {\n    any n: u32\n    n < #\n}",
    "use std.math",
    "fn new_#() -> u32 {\n    struct Inner { a: u32 }\n    fn inner(i: Inner) -> u32 { i.a }\n    inner(Inner { a: # })\n}",
    "ghost fn new_#(n: u32) -> bool { n > # }",
    "fn new_#() -> impl Iter<Item = u32> { (0u32..#).iter() }",
    "impl Release for New# {\n    fn release(mut self) { self.a = # }\n}",
    "impl Clone for New# {\n    fn clone(self) -> New# { New# { a: self.a +% 1 } }\n}",
    "service Asks# {\n    fn ask(n: u32) -> u32\n}\nstruct Answers# {}\nimpl Asks# for Answers# {\n    fn ask(self, n: u32) -> u32 { n +% # }\n}\nfn new_#() -> u32 {\n    provide Asks# = Answers# {}\n    Asks#.ask(1)\n}",
    "trait New# {\n    fn new_#(self) -> u32 { # }\n}\nimpl<T: Clone> New# for Vec<T> {}\nfn makes_#(xs: Vec<u8>) -> u32 { xs.new_#() }",
    "fn size_#() -> usize { # + 1 }",
    "struct Room# { a: [u8; size_#() * 2] }",
    "fn room_#() -> u8 {\n    let all = [7u8; size_#() + 1]\n    all[0]\n}",
    "@derive(Debug, Eq)\nstruct Holds# { a: New#, b: Vec<u32> }",
    "comptime fn derive_new#(t: Type) -> Code { quote { impl $t { fn derived_#(self) -> u32 { # } } } }",
    "@derive(New#)\nstruct Derives# { a: u32 }",
    "macro made_#(input: Tokens) -> Code { quote { ($input) + # } }",
    "fn uses_#(n: u32) -> u32 { made_#! { n } }",
    "macro makes_#(input: Tokens) -> Code {\n    quote {\n        macro made_#(input: Tokens) -> Code { quote { ($$input) * # } }\n        fn beside_#() -> u32 { missing_# }\n    }\n}",
    "makes_#! {}",
    "macro noted_#(args: Tokens, item: Item) -> Code {\n    let shown = item.name.to_string()\n    quote { const NOTED_#: str = $shown }\n}",
    "@noted_#\nfn new_#() -> u32 { # }",
    "macro kept_#(args: Tokens, item: Item) -> Item {\n    let table = Code.ident(\"Kept#\")\n    item.beside(quote { struct $table { n: u32 } })\n}",
    "@kept_#\nfn new_#() -> u32 { # }",
    "fn keeps_#() -> u32 { Kept# { n: # }.n }",
];

fn declared_names(text: &str) -> Vec<&str> {
    let words: Vec<&str> = words(text).into_iter().map(|(lo, hi)| &text[lo..hi]).collect();
    let introduces = |w: &str| ["fn", "struct", "enum", "trait", "const", "type", "service", "law"].contains(&w);
    words.windows(3).filter(|w| introduces(w[0]) && w[1] == " ").map(|w| w[2]).filter(|w| !["main", "self"].contains(w)).collect()
}

fn with_word(text: &str, from: &str, to: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut at = 0;
    for (lo, hi) in words(text) {
        out.push_str(&text[at..lo]);
        out.push_str(if text[lo..hi] == *from { to } else { &text[lo..hi] });
        at = hi;
    }
    out
}

fn edit_items(r: &mut Rng, sources: &mut Sources) {
    let file = r.below(sources.len());
    let text = sources[file].1.clone();
    let lines: Vec<&str> = text.split('\n').collect();
    let starts = item_starts(&lines);
    let names = declared_names(&text);
    if starts.len() < 2 {
        sources[file].1 = edit(r, &text);
        return;
    }
    let extent = |i: usize| starts[i]..starts.get(i + 1).copied().unwrap_or(lines.len());
    let without = |i: usize| [&lines[..extent(i).start], &lines[extent(i).end..]].concat().join("\n");
    let picked = r.below(starts.len());
    let item = lines[extent(picked)].join("\n");
    let insert = |r: &mut Rng, text: &str, item: &str| {
        let lines: Vec<&str> = text.split('\n').collect();
        let starts = item_starts(&lines);
        let at = if starts.is_empty() || r.chance(20) { lines.len() } else { starts[r.below(starts.len())] };
        [&lines[..at], &[item, ""], &lines[at..]].concat().join("\n")
    };
    match r.below(16) {
        0 | 1 => {
            let some = if r.chance(70) { WITHOUT_MACROS } else { NEW_ITEMS.len() };
            let item = NEW_ITEMS[r.below(some)].replace('#', &r.below(4).to_string());
            sources[file].1 = insert(r, &text, &item);
        }
        2 => sources[file].1 = without(picked),
        3 => sources[file].1 = insert(r, &without(picked), item.trim_end()),
        4 => {
            let other = r.below(sources.len());
            sources[file].1 = without(picked);
            sources[other].1 = insert(r, &sources[other].1.clone(), item.trim_end());
        }
        5 => sources[file].1 = insert(r, &text, item.trim_end()),
        6 if !names.is_empty() => {
            let name = names[r.below(names.len())];
            let new = format!("{name}_{}", r.below(3));
            sources.iter_mut().for_each(|s| s.1 = with_word(&s.1, name, &new));
        }
        7 if !names.is_empty() => {
            let name = names[r.below(names.len())];
            let new = if r.chance(50) { names[r.below(names.len())].to_owned() } else { format!("{name}_{}", r.below(3)) };
            sources[file].1 = with_word(&text, name, &new);
        }
        8 | 9 if !names.is_empty() => {
            let name = names[r.below(names.len())];
            let new = if r.chance(30) { names[r.below(names.len())].to_owned() } else { format!("{name}_{}", r.below(3)) };
            let places: Vec<_> = words(&text).into_iter().filter(|(lo, hi)| text[*lo..*hi] == *name).collect();
            let (lo, hi) = places[r.below(places.len())];
            sources[file].1 = format!("{}{new}{}", &text[..lo], &text[hi..]);
        }
        10 => {
            let all = words(&text);
            let marks: Vec<_> = all.into_iter().filter(|(lo, hi)| ["{", "}", "(", ")", ",", ":", "="].contains(&&text[*lo..*hi])).collect();
            if marks.is_empty() {
                return;
            }
            let (lo, hi) = marks[r.below(marks.len())];
            let new = ["", "", "{", "}", "(", ")"][r.below(6)];
            sources[file].1 = format!("{}{new}{}", &text[..lo], &text[hi..]);
        }
        11 => {
            let inside: Vec<usize> = (0..lines.len()).filter(|i| lines[*i].starts_with("    ")).collect();
            let i = if inside.is_empty() { 0 } else { inside[r.below(inside.len())] };
            let new = ["    c: u32,", "    fn more(self) -> u32 { 1 }", "    Extra,", "    }", "    fn inner() -> u32 { 2 }", "    \"", "    /*"][r.below(7)];
            sources[file].1 = [&lines[..i], &[new], &lines[i..]].concat().join("\n");
        }
        12 => {
            let uses: Vec<usize> = (0..lines.len()).filter(|i| lines[*i].trim_start_matches("pub ").starts_with("use ")).collect();
            if uses.is_empty() {
                sources[file].1 = format!("use std.math\n{text}");
                return;
            }
            let i = uses[r.below(uses.len())];
            let changed = if r.chance(50) { String::new() } else { format!("{} as other", lines[i]) };
            sources[file].1 = [&lines[..i], &[&changed], &lines[i + 1..]].concat().join("\n");
        }
        13 => {
            let i = extent(picked).start;
            let new = if let Some(rest) = lines[i].strip_prefix("pub ") { rest.to_owned() } else { format!("pub {}", lines[i]) };
            sources[file].1 = [&lines[..i], &[&new], &lines[i + 1..]].concat().join("\n");
        }
        14 => {
            let bodies: Vec<usize> = extent(picked).filter(|i| lines[*i].starts_with("    ")).collect();
            if bodies.len() < 2 {
                sources[file].1 = without(picked);
                return;
            }
            let i = bodies[r.below(bodies.len())];
            sources[file].1 = [&lines[..i], &lines[i + 1..]].concat().join("\n");
        }
        _ => sources[file].1 = edit(r, &text),
    }
}

fn with_one_more_parameter(text: &str, name: &str, param: &str) -> String {
    let mut out = text.to_owned();
    let places = words(text);
    for (lo, hi) in places.into_iter().rev().filter(|(lo, hi)| text[*lo..*hi] == *name && text[*hi..].starts_with('(')) {
        let mut open = 0;
        let end = text[hi..].char_indices().find(|(_, c)| {
            open += (*c == '(') as i32 - (*c == ')') as i32;
            open == 0
        });
        let Some((end, _)) = end else { continue };
        let more = if text[..lo].ends_with("fn ") { param } else { "7" };
        out.insert_str(hi + end, &format!("{}{more}", if end == 1 { "" } else { ", " }));
    }
    out
}

fn edit_a_type(r: &mut Rng, text: &str) -> String {
    let (n, of) = (r.below(9), ["Size", "Kind"][r.below(2)]);
    let method = ["area", "grow", "more", "told"][r.below(4)];
    let added = match r.below(9) {
        0 => format!("pub struct {of} {{ pub w: u32, pub h: u32 }}\n\nimpl {of} {{\n    pub fn {method}(self) -> u32 {{ self.w +% {n} }}\n}}\n"),
        1 => format!("pub enum {of} {{\n    Small\n    Large\n    Other{n}\n}}\n"),
        2 => format!("impl shapes.{of} {{\n    pub fn {method}(self) -> u32 {{ {n} }}\n}}\n"),
        3 => format!("impl {of} {{\n    pub fn {method}(self) -> u32 {{ {n} }}\n}}\n"),
        4 => format!("impl Display for {of} {{\n    fn fmt(self, mut out: Fmt) {{ out.write(\"{n}\") }}\n}}\n"),
        5 => format!("fn uses_{method}_{n}(s: shapes.{of}) -> u32 {{ s.{method}() }}\n"),
        6 => format!("fn shows_{n}(k: shapes.Kind) -> u32 {{\n    match k {{\n        Small => {n}\n        Large => 1\n    }}\n}}\n"),
        7 => return format!("use shapes.{of}{}\n{text}", ["", " as Size", " as Kind"][r.below(3)]),
        _ if text.contains("    Large\n}") => return text.replace("    Large\n}", &format!("    Large\n    Huge{n}\n}}")),
        _ => return text.replace(&format!("    Huge{n}\n"), ""),
    };
    format!("{text}\n{added}")
}

fn edit_names(r: &mut Rng, sources: &mut Sources) {
    let file = r.below(sources.len());
    let text = sources[file].1.clone();
    let everywhere: Vec<String> = sources.iter().flat_map(|s| declared_names(&s.1)).map(str::to_owned).collect();
    let here = declared_names(&text);
    match r.below(15) {
        12 | 13 => sources[file].1 = edit_a_type(r, &text),
        0..3 if !everywhere.is_empty() => {
            let name = &everywhere[r.below(everywhere.len())];
            let n = r.below(9);
            sources[file].1 = match r.below(3) {
                0 => format!("{text}\npub fn {name}(n: u32) -> u32 {{ n ^ {n} }}\n"),
                1 => format!("{text}\npub const {name}: u32 = {n}\n"),
                _ => format!("{text}\nfn uses_{name}_{n}() -> u32 {{\n    let {name} = {n}u32\n    {name}\n}}\n"),
            };
        }
        3 | 4 if !everywhere.is_empty() => {
            let name = &everywhere[r.below(everywhere.len())];
            let param = format!("extra_{}: u32", r.below(1000));
            sources.iter_mut().for_each(|s| s.1 = with_one_more_parameter(&s.1, name, &param));
        }
        5 | 6 => sources[file].1 = edit_body(r, &text),
        7 if !here.is_empty() && !everywhere.is_empty() => {
            let (from, to) = (here[r.below(here.len())], &everywhere[r.below(everywhere.len())]);
            let places: Vec<_> = words(&text).into_iter().filter(|(lo, hi)| text[*lo..*hi] == *from).collect();
            let (lo, hi) = places[r.below(places.len())];
            sources[file].1 = if r.chance(40) { with_word(&text, from, to) } else { format!("{}{to}{}", &text[..lo], &text[hi..]) };
        }
        8 => sources[file].1 = edit_signature(r, &text),
        9 if !everywhere.is_empty() => {
            let from = &sources[r.below(sources.len())].0;
            let name = &everywhere[r.below(everywhere.len())];
            let alias = if r.chance(40) { format!(" as {}", everywhere[r.below(everywhere.len())]) } else { String::new() };
            let first = if r.chance(30) { "pub use" } else { "use" };
            sources[file].1 = format!("{first} {}.{name}{alias}\n{text}", module_of(from));
        }
        _ => edit_items(r, sources),
    }
}

fn edit_imports(r: &mut Rng, sources: &mut Sources) {
    let is_import = |l: &str| l.trim_start_matches("pub ").starts_with("use ");
    let with_some: Vec<usize> = (0..sources.len()).filter(|i| sources[*i].1.lines().any(is_import)).collect();
    if with_some.is_empty() || r.chance(45) {
        return edit_names(r, sources);
    }
    let everywhere: Vec<String> = sources.iter().flat_map(|s| declared_names(&s.1)).map(str::to_owned).collect();
    let file = with_some[r.below(with_some.len())];
    let mut lines: Vec<String> = sources[file].1.lines().map(str::to_owned).collect();
    let places: Vec<usize> = (0..lines.len()).filter(|i| is_import(&lines[*i])).collect();
    let at = places[r.below(places.len())];
    let line = lines[at].clone();
    let list = line.split_once(".{").and_then(|(path, rest)| Some((path.to_owned(), rest.strip_suffix('}')?.split(", ").map(str::to_owned).collect::<Vec<_>>())));
    let whole = |path: &str, names: &[String]| format!("{path}.{{{}}}", names.join(", "));
    match (r.below(8), list) {
        (0 | 1, Some((path, mut names))) if !everywhere.is_empty() => {
            names.insert(r.below(names.len() + 1), everywhere[r.below(everywhere.len())].clone());
            lines[at] = whole(&path, &names);
        }
        (2, Some((path, mut names))) if names.len() > 1 => {
            names.remove(r.below(names.len()));
            lines[at] = whole(&path, &names);
        }
        (3, Some((path, mut names))) => {
            names.rotate_left(1);
            lines[at] = whole(&path, &names);
        }
        (4, Some((path, names))) => _ = lines.splice(at..=at, names.iter().map(|n| format!("{path}.{n}"))),
        (0..5, None) => {
            if let Some((path, name)) = line.rsplit_once('.').filter(|(_, name)| !name.contains(" as ")) {
                let more = if everywhere.is_empty() || r.chance(50) { "self".to_owned() } else { everywhere[r.below(everywhere.len())].clone() };
                lines[at] = whole(path, &[name.to_owned(), more]);
            }
        }
        (5, _) => lines[at] = line.strip_prefix("pub ").map_or_else(|| format!("pub {line}"), str::to_owned),
        (6, _) => _ = lines.remove(at),
        _ => {
            let line = lines.remove(at);
            lines.insert(places[r.below(places.len())].min(lines.len()), line);
        }
    }
    sources[file].1 = lines.join("\n") + "\n";
}

fn module_of(file: &str) -> String {
    file.trim_end_matches(".dream").replace('/', ".")
}

fn edit_files(r: &mut Rng, sources: &mut Sources) {
    const NAMES: [&str; 6] = ["part_a.dream", "part_b.dream", "deep/part_a.dream", "deep/part_b.dream", "deep.dream", "zeta.dream"];
    let name = NAMES[r.below(NAMES.len())].to_owned();
    let is_taken = sources.iter().any(|s| s.0 == name);
    let others: Vec<usize> = (0..sources.len()).filter(|i| sources[*i].0 != "main.dream").collect();
    let picked = if others.is_empty() { None } else { Some(others[r.below(others.len())]) };
    let renamed = |text: &str, from: &str, to: &str| text.replace(&format!("use {from}."), &format!("use {to}."));
    const PROOFS: [&str; 5] = ["law proven_# {\n    any n: u32\n    n *% 0 == 0\n}", "ghost fn new_#(n: u32) -> bool { n > # }", "use std.math", "law rests_# {\n    any n: u32\n    new_#(n) implies n > 0\n}", "fn new_#() {}"];
    match (r.below(9), picked) {
        (8, _) => {
            let owner = if r.chance(70) { "main.dream".to_owned() } else { sources[r.below(sources.len())].0.clone() };
            let Some(owner) = owner.strip_suffix(".dream").filter(|o| !o.ends_with(".proof")).map(|o| format!("{o}.proof.dream")) else { return };
            let choice = if r.chance(80) { PROOFS.len() - 1 } else { PROOFS.len() };
            let more = PROOFS[r.below(choice)].replace('#', &r.below(3).to_string());
            match sources.iter_mut().find(|s| s.0 == owner) {
                Some(s) => s.1 = format!("{}\n{more}\n", s.1),
                None => sources.push((owner, format!("{more}\n"))),
            }
        }
        (0..3, _) if !is_taken => {
            let file = r.below(sources.len());
            let text = sources[file].1.clone();
            let lines: Vec<&str> = text.split('\n').collect();
            let starts = item_starts(&lines);
            if starts.is_empty() {
                return;
            }
            let i = r.below(starts.len());
            let (start, end) = (starts[i], starts.get(i + 1).copied().unwrap_or(lines.len()));
            let item = lines[start..end].join("\n");
            let kept = [&lines[..start], &lines[end..]].concat().join("\n");
            let names: Vec<String> = declared_names(&item).into_iter().map(str::to_owned).collect();
            let uses = names.first().filter(|_| r.chance(90)).map_or(String::new(), |n| format!("use {}.{n}\n", module_of(&name)));
            let imports: String = lines.iter().filter(|l| l.starts_with("use ") && r.chance(80)).map(|l| format!("{l}\n")).collect();
            sources[file].1 = format!("{uses}{kept}");
            let item = if item.starts_with(['@', 'p']) { item } else { format!("pub {item}") };
            sources.push((name, format!("{imports}\n{item}\n")));
        }
        (3, Some(i)) => _ = sources.remove(i),
        (4, Some(i)) if !is_taken => {
            let (from, to) = (module_of(&sources[i].0), module_of(&name));
            sources[i].0 = name;
            if r.chance(80) {
                sources.iter_mut().for_each(|s| s.1 = renamed(&s.1, &from, &to));
            }
        }
        (5, Some(i)) if !is_taken => {
            let text = sources[i].1.clone();
            let (from, to) = (module_of(&sources[i].0), module_of(&name));
            sources.push((name, text));
            let user = r.below(sources.len());
            sources[user].1 = renamed(&sources[user].1, &from, &to);
        }
        (6, Some(i)) => {
            let (module, text) = (module_of(&sources[i].0), sources.remove(i).1);
            let file = r.below(sources.len());
            let uses = format!("use {module}.");
            let into: Vec<&str> = sources[file].1.lines().filter(|l| !l.starts_with(&uses)).collect();
            sources[file].1 = format!("{}\n\n{text}", into.join("\n"));
        }
        (7, _) => {
            let file = r.below(sources.len());
            sources[file].1 = format!("use {}\n{}", module_of(&name), sources[file].1);
        }
        _ => edit_items(r, sources),
    }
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

static COMPILER: LazyLock<PathBuf> = LazyLock::new(|| with_and_without_std().0);
static WITHOUT_STD: LazyLock<PathBuf> = LazyLock::new(|| with_and_without_std().1);

fn with_and_without_std() -> (PathBuf, PathBuf) {
    static BOTH: LazyLock<(PathBuf, PathBuf)> = LazyLock::new(|| {
        let given: PathBuf = std::env::var_os("DREAM_FUZZ_COMPILER").unwrap_or_else(|| env!("CARGO_BIN_EXE_dream").into()).into();
        let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("compilers-of-edits");
        std::fs::create_dir_all(&folder).unwrap();
        let lock = std::fs::File::create(folder.join("lock")).unwrap();
        lock.lock().unwrap();
        let facts = std::fs::metadata(&given).unwrap();
        let says = format!("{} {} {:?}", given.display(), facts.len(), facts.modified().unwrap());
        let both = ["with", "without"].map(|f| folder.join(f).join(given.file_name().unwrap()));
        if std::fs::read_to_string(folder.join("is")).is_ok_and(|is| is == says) && both.iter().all(|c| c.is_file()) {
            return both.into();
        }
        let _ = std::fs::remove_file(folder.join("is"));
        for compiler in &both {
            let _ = std::fs::remove_dir_all(compiler.parent().unwrap());
            std::fs::create_dir_all(compiler.parent().unwrap()).unwrap();
        }
        std::fs::copy(&given, &both[0]).unwrap();
        std::fs::hard_link(&both[0], &both[1]).unwrap();
        ["std.new", "std32.new"].iter().for_each(|new| std::fs::create_dir(both[1].with_extension(new)).unwrap());
        std::fs::write(folder.join("is"), says).unwrap();
        both.into()
    });
    BOTH.clone()
}

fn command(compiler: &Path, dir: &Path, args: &[&str]) -> Command {
    let mut c = Command::new(compiler);
    c.args(args).current_dir(dir).env("NO_COLOR", "1").env("DREAM_DIAGNOSTICS", "text").env("DREAM_WAITS_FOR_STD", "1").stdin(Stdio::null());
    c
}

fn always_with_a_new_state(dir: &Path) -> Command {
    let mut c = command(&COMPILER, dir, &[]);
    c.env("DREAM_REFRESH", "always");
    c
}

const OF_USER: &str = "";

fn build(dir: &Path, how: &[&str], cache: &str, output: &str) -> Built {
    build_with(command(&COMPILER, dir, &[]), dir, how, cache, output)
}

fn build_with(mut compiler: Command, dir: &Path, how: &[&str], cache: &str, output: &str) -> Built {
    let path = dir.join(output);
    let mut args = how.to_vec();
    args.extend(["main.dream", "--time"]);
    args.extend(Some(cache).filter(|c| *c != OF_USER));
    if how[0] != "check" {
        args.extend(["-o", output]);
    }
    let Output { status, stderr, .. } = compiler.args(&args).output().unwrap();
    let program = (how[0] != "check" && status.success()).then(|| std::fs::read(&path).unwrap_or_else(|e| panic!("{e}: {} after {args:?} succeeded\n{}", path.display(), String::from_utf8_lossy(&stderr))));
    if cfg!(windows) {
        wait_for_new_states(dir);
    }
    let text = String::from_utf8(stderr).unwrap();
    let (table, rest) = text.find("phase  ").map_or(("", ""), |at| text[at..].split_at(text[at..].find("\ntotal").and_then(|t| Some(t + 1 + text[at + t + 1..].find('\n')? + 1)).unwrap()));
    let diagnostics = format!("{}{rest}", &text[..text.len() - table.len() - rest.len()]);
    Built { quick: table.contains("\ncompare "), code: status.code(), diagnostics, program }
}

fn save_again(dir: &Path, sources: &Sources) {
    for (name, text) in sources {
        write_when_free(&dir.join(name), text.as_bytes());
    }
}

const EDITOR: &[&str] = &["lsp-worker"];
const ROOT: &str = "dream.toml";

fn ask_the_worker(mut compiler: Command, job: &Json) -> Output {
    let mut child = compiler.args(EDITOR).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    child.stdin.take().unwrap().write_all(job.to_string().as_bytes()).unwrap();
    patient::output(child)
}

const QUESTIONS: [&str; 5] = ["hover", "definition", "references", "highlight", "completion"];

fn seen_in_the_editor(compiler: impl Fn() -> Command, dir: &Path, sources: &Sources, is_kept: bool, seed: u64) -> Built {
    let shown = |(name, text): &(String, String)| Json::object([("path", (*dir.join(name).to_string_lossy()).into()), ("text", text[..].into())]);
    let open: Vec<&(String, String)> = sources.iter().enumerate().filter(|(i, s)| *i == 0 || s.1.len() % 3 == 0).map(|s| s.1).collect();
    let job = |task: &str, position: Json| {
        let documents = open.iter().map(|s| shown(s)).collect();
        let program = if sources.iter().any(|s| s.0 == ROOT && s.1.contains("[workspace]")) { Json::from(&*dir.join(ROOT).to_string_lossy()) } else { Json::Null };
        Json::object([("task", task.into()), ("units", "utf-8".into()), ("documents", Json::List(documents)), ("others", Json::List(vec![])), ("cache", is_kept.into()), ("position", position), ("program", program)])
    };
    let Output { status, stdout, stderr } = ask_the_worker(compiler(), &job("analyze", Json::Null));
    if cfg!(windows) {
        wait_for_new_states(dir);
    }
    let mut lines: Vec<&str> = std::str::from_utf8(&stdout).unwrap().lines().collect();
    lines.retain(|l| !l.starts_with("{\"lasts\""));
    let count = lines.len();
    lines.retain(|l| !l.ends_with("\"done\":false}"));
    let quick = lines.len() == count;
    lines.sort();
    let mut diagnostics = lines.join("\n") + std::str::from_utf8(&stderr).unwrap();
    let mut r = Rng::new(seed);
    let text = &open[0].1;
    let mut words = words(text);
    words.retain(|w| text[w.0..].starts_with(|c: char| c.is_alphabetic() || c == '.'));
    let task = r.pick(&QUESTIONS);
    let at = if words.is_empty() { 0 } else { r.pick(&words).1 };
    let before = &text[..at];
    let position = Json::object([("line", (before.matches('\n').count() as u32).into()), ("character", ((at - before.rfind('\n').map_or(0, |n| n + 1)) as u32).into())]);
    let answer = ask_the_worker(compiler(), &job(task, position));
    diagnostics += &format!("\n{task} at {at}: {}{}", String::from_utf8_lossy(&answer.stdout), String::from_utf8_lossy(&answer.stderr));
    Built { quick, code: status.code(), diagnostics, program: None }
}

const MODES: [&[&str]; 3] = [&["build", "--debug"], &["build", "--release", "--target=x86_64-linux"], &["check"]];

const SHADER_MODES: [&[&str]; 5] = [MODES[0], MODES[1], MODES[2], &["build", "--debug", "--target=x86_64-windows"], &["build", "--release", "--target=aarch64-macos"]];

const ITEM_MODES: [&[&str]; 4] = [MODES[0], MODES[1], MODES[2], &["test", "--no-run", "--debug"]];

const ORDERS_FOR_LINUX: &[&str] = &["test", "--no-run", "--orders", "--target=x86_64-linux"];
const ORDERS: &[&str] = if cfg!(any(target_os = "linux", target_os = "freebsd")) { &["test", "--orders"] } else { ORDERS_FOR_LINUX };
const COVERAGE: &[&str] = if cfg!(windows) { &["test", "--no-run", "--coverage", "--target=x86_64-linux"] } else { &["test", "--coverage"] };
const PROVES: [&[&str]; 18] = [
    &["check"],
    &["check", "--leaks"],
    &["build", "--debug"],
    &["build", "--release"],
    &["build", "--small"],
    &["build", "--release", "--target=wasm32-wasi"],
    &["build", "--release", "--target=aarch64-macos"],
    &["build", "--release", "--validate", "--target=x86_64-linux"],
    &["build", "--release", "--emit=thir"],
    &["build", "--release", "--emit=ir"],
    &["build", "--release", "--emit=checks"],
    &["build", "--release", "-o", "first.a"],
    &["build", "--release", "-o", "first.so"],
    &["test", "--no-run"],
    &["test", "--no-run", "--release"],
    &["test", "--no-run", "--small"],
    ORDERS_FOR_LINUX,
    &["test", "--no-run", "--fuzz"],
];
const PROVES_AND_RUNS: [&[&str]; 11] = [&["run"], &["run", "--release"], &["run", "--count-checks"], &["bench"], &["test"], &["test", "--release"], &["test", "-O"], &["test", "--small"], ORDERS, &["test", "--fuzz"], COVERAGE];
const FAILURES: usize = 8;
const CHANCE_OF_ANOTHER_TREE: usize = 20;
const CHANCE_OF_NO_STD: usize = 10;
const CHANCE_OF_WAITING_FOR_STD: usize = 5;
const CHANCE_OF_ANOTHER_COMMAND: usize = 10;
const CHANCE_OF_ANOTHER_MODE: usize = 40;

const CHANCE_OF_THE_LAST: usize = 40;

fn campaign(name: &str, cases: usize, steps: usize, modes: &[&[&str]], edit: impl Fn(&mut Rng, &mut Sources) + Sync, start: impl Fn(usize) -> Sources + Sync) -> f64 {
    campaign_that_goes_on(CHANCE_OF_THE_LAST, name, cases, steps, modes, edit, start)
}

fn campaign_that_goes_on(chance_of_the_last: usize, name: &str, cases: usize, steps: usize, modes: &[&[&str]], edit: impl Fn(&mut Rng, &mut Sources) + Sync, start: impl Fn(usize) -> Sources + Sync) -> f64 {
    let number = |name: &str| std::env::var(name).ok().and_then(|v| v.parse::<usize>().ok());
    let only = std::env::var("DREAM_FUZZ_ONLY").ok();
    if only.as_ref().is_some_and(|o| o != name) {
        return 1.0;
    }
    let (first, cases) = (number("DREAM_FUZZ_FROM").unwrap_or(0), number("DREAM_FUZZ").unwrap_or(cases));
    let root = fresh(&format!("{name}-{first}"));
    ["std.new", "std32.new"].iter().for_each(|new| std::fs::create_dir_all(root.join("of_all/dream").join(new)).unwrap());
    let begun = AtomicUsize::new(0);
    let (accepted, rejected, quick, chances) = (AtomicUsize::new(0), AtomicUsize::new(0), AtomicUsize::new(0), AtomicUsize::new(0));
    let failed = std::sync::Mutex::new(vec![]);
    let run = |case: usize| {
        let seed = first + case;
        let mut dir = root.join(seed.to_string());
        std::fs::create_dir_all(&dir).unwrap();
        let (mut r, mut moves, mut images) = (Rng::new(seed as u64), Rng::new(seed as u64 ^ 0x5eed), Rng::new(seed as u64 ^ 0x57d));
        let begins_without_std = images.chance(50);
        let mut trees = vec![dir.clone()];
        let mut good = start(seed);
        let mut last = good.clone();
        let mut built: HashSet<&[&str]> = HashSet::new();
        let mut built_last: Option<&[&str]> = None;
        for step in 0..steps {
            let another = |last: &[&str]| modes.iter().copied().find(|m| m[0] == "build" && last[0] == "build" && *m != last);
            let another_mode = built_last.and_then(another).filter(|_| moves.chance(CHANCE_OF_ANOTHER_MODE));
            let in_another_mode = another_mode.is_some();
            let mut now = if in_another_mode || r.chance(chance_of_the_last) { last } else { good.clone() };
            if in_another_mode {
                wait_for_new_states(&dir);
                states_kept_for_the_user(&dir).iter().chain([&dir.join("store")]).filter(|f| f.is_dir()).for_each(|f| wait_until_nobody_writes(f));
            } else if step > 0 {
                for _ in 0..r.range(1, 2) {
                    edit(&mut r, &mut now);
                }
            }
            if step > 0 && !in_another_mode && seed % 3 != 0 && moves.chance(CHANCE_OF_ANOTHER_TREE) {
                dir = root.join(format!("{seed}-{step}"));
                std::fs::create_dir_all(&dir).unwrap();
                trees.push(dir.clone());
                built.clear();
            }
            if !in_another_mode {
                save(&dir, &now);
            }
            let how = another_mode.unwrap_or_else(|| r.pick(modes));
            let is_without_std = how != EDITOR && begins_without_std && (step == 0 || images.chance(CHANCE_OF_NO_STD));
            let waits_for_std = images.chance(CHANCE_OF_WAITING_FOR_STD);
            let of_user = if seed % 3 == 0 { "--cache=store" } else { OF_USER };
            if how != EDITOR && !in_another_mode && (step == 0 && images.chance(50) || step > 0 && images.chance(CHANCE_OF_ANOTHER_COMMAND)) {
                let which = images.below(PROVES.len() + if name == RESTS { PROVES_AND_RUNS.len() } else { 0 });
                let mut before = PROVES.iter().chain(&PROVES_AND_RUNS).nth(which).unwrap().to_vec();
                if before[0] == "build" && !before.contains(&"-o") {
                    before.extend(["-o", "first"]);
                }
                before.extend(Some(of_user).filter(|c| *c != OF_USER));
                before.push("main.dream");
                let mut other = command(if is_without_std { &WITHOUT_STD } else { &COMPILER }, &dir, &before);
                if is_without_std && !waits_for_std {
                    other.env_remove("DREAM_WAITS_FOR_STD");
                }
                let ended = other.env("XDG_CACHE_HOME", root.join("of_all")).output().unwrap();
                assert!(ended.status.code().is_some_and(|c| c < 128), "{name}: case {seed}, step {step}: {before:?} in {} ended with {}\n{}", dir.display(), ended.status, String::from_utf8_lossy(&ended.stderr));
            }
            let had_a_state = !is_without_std && !built.insert(how);
            chances.fetch_add(had_a_state as usize, Ordering::Relaxed);
            if how == EDITOR && step % 3 == 1 {
                std::fs::write(dir.join(&now[0].0), "fn not_saved_yet() {").unwrap();
            }
            if let Some(steps) = std::env::var_os("DREAM_FUZZ_STEPS") {
                let copy = Path::new(&steps).join(step.to_string());
                std::fs::create_dir_all(&copy).unwrap();
                save(&copy, &now);
                std::fs::write(copy.join("how"), how.join(" ")).unwrap();
            }
            let asked = (seed * steps + step) as u64;
            let compiler = || {
                let mut compiler = command(&COMPILER, &dir, &[]);
                compiler.env("XDG_CACHE_HOME", root.join("of_all")).env("DREAM_SHARES", "always");
                compiler
            };
            let incremental = || {
                let compiler = || {
                    let mut compiler = compiler();
                    if is_without_std {
                        compiler = command(&WITHOUT_STD, &dir, &[]);
                        compiler.env("XDG_CACHE_HOME", root.join("of_all")).env("DREAM_SHARES", "always");
                        if !waits_for_std {
                            compiler.env_remove("DREAM_WAITS_FOR_STD");
                        }
                    }
                    compiler.env("DREAM_SHOW_EVERY_CRASH", "1").env("DREAM_COMPARES_ANSWERS", "1");
                    match seed % 4 {
                        1 => _ = compiler.env("DREAM_REFRESH", "always"),
                        3 => _ = compiler.env("DREAM_UNPACKED_AT_ONCE", "1"),
                        _ => {}
                    }
                    compiler
                };
                let built = if how == EDITOR { seen_in_the_editor(compiler, &dir, &now, true, asked) } else { build_with(compiler(), &dir, how, of_user, "program") };
                if seed % 4 == 1 || cfg!(windows) && seed % 4 != 2 {
                    wait_for_new_states(&dir);
                }
                built
            };
            let (clean, first) = std::thread::scope(|s| {
                let first = s.spawn(incremental);
                let clean = if how == EDITOR { seen_in_the_editor(compiler, &dir, &now, false, asked) } else { build(&dir, how, "--no-cache", "clean") };
                (clean, first.join().unwrap())
            });
            let mut first = Some(first);
            for again in 0..1 + r.below(2) {
                if again > 0 && asked % 2 == 0 {
                    save_again(&dir, &now);
                }
                let reused = first.take().unwrap_or_else(incremental);
                assert!(reused == clean, "{name}: case {seed}, step {step}, {how:?}, build {again} in {}\nincremental: {}\nclean: {}", dir.display(), reused.describe(), clean.describe());
                quick.fetch_add((again == 0 && had_a_state && reused.quick) as usize, Ordering::Relaxed);
                begun.fetch_add((again == 0 && in_another_mode && !had_a_state && reused.quick) as usize, Ordering::Relaxed);
            }
            let valid = clean.code == Some(0) && !clean.diagnostics.contains("\"severity\":1");
            built_last = valid.then_some(how);
            if valid { &accepted } else { &rejected }.fetch_add(1, Ordering::Relaxed);
            if valid || clean.diagnostics.contains("E07") && r.chance(50) {
                good = now.clone();
            }
            last = now;
        }
        trees.iter().for_each(|dir| {
            wait_for_new_states(dir);
            remove(dir);
        });
    };
    par_for(cases, 1, |case| {
        if failed.lock().unwrap().len() < FAILURES
            && let Err(why) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(case)))
        {
            let why = why.downcast::<String>().map_or_else(|why| why.downcast_ref::<&str>().unwrap_or(&"").to_string(), |why| *why);
            failed.lock().unwrap().push((first + case, why));
        }
    });
    remove(&root.join("of_all"));
    let failed = failed.into_inner().unwrap();
    let cases: Vec<usize> = failed.iter().map(|f| f.0).collect();
    assert!(failed.is_empty(), "{name}: cases {cases:?} failed\n{}", failed.iter().map(|(case, why)| format!("case {case}: {why}\n")).collect::<String>());
    let (accepted, rejected) = (accepted.into_inner(), rejected.into_inner());
    assert!(only.is_some() || accepted * 8 > rejected && rejected > 0, "{name}: {accepted} accepted, {rejected} rejected");
    let quick = quick.into_inner() as f64 / chances.into_inner() as f64;
    println!("{name}: {accepted} accepted, {rejected} rejected, {quick:.2} took over the last state where there was one, {} began with that of another mode", begun.into_inner());
    quick
}

fn may_be_removed(place: &Path) {
    let Ok(found) = place.symlink_metadata() else { return };
    if found.is_dir() {
        std::fs::read_dir(place).into_iter().flatten().flatten().for_each(|e| may_be_removed(&e.path()));
    } else if found.is_file() && found.permissions().readonly() {
        let mut rights = found.permissions();
        rights.set_readonly(false);
        let _ = std::fs::set_permissions(place, rights);
    }
}

fn remove(dir: &Path) {
    while std::fs::remove_dir_all(dir).is_err() && dir.exists() {
        if on_wine::is_wine() {
            may_be_removed(dir);
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
}

fn write_when_free(path: &Path, bytes: &[u8]) {
    const ROUNDS: usize = 400;
    let is_done = |_| std::fs::write(path, bytes).is_ok() || !cfg!(windows) || { std::thread::sleep(std::time::Duration::from_millis(5)); false };
    assert!((0..ROUNDS).any(is_done) && std::fs::read(path).unwrap() == bytes);
}

fn in_a_file(edit: impl Fn(&mut Rng, &str) -> String + Sync) -> impl Fn(&mut Rng, &mut Sources) + Sync {
    move |r, sources| {
        let file = r.below(sources.len());
        sources[file].1 = edit(r, &sources[file].1);
    }
}

const FAULT: &str = "//~";
const FAULT_MODES: [&[&str]; 5] = [MODES[0], MODES[1], MODES[2], ITEM_MODES[3], EDITOR];
const RESTS_ON_OTHERS: &str = include_str!("data/rests_on_others.dream");

const FAULTS_IN_A_BODY: [&str; 12] = [
    "let fault_#: u32 = \"a\"",
    "missing_#()",
    "assert 2 < #",
    "let fault_#: Vec<u8> = []; let taken_# = fault_#; let again_# = fault_#",
    "Out.println(\"#\")",
    "let fault_#: Vec<u64> = [#]",
    "let = #",
    "return \"#\"",
    "for i in 0..4usize { let fault_# = [1u32, 2][i] }",
    "fail Missing#",
    "var fault_# = #",
    "}",
];
const FAULTS_BESIDE_ITEMS: [&str; 9] = [
    "fn fault_#() -> u32 { \"a\" }",
    "const FAULT_#: u32 = missing_#",
    "use missing_#.{Thing}",
    "struct Fault# { a: Missing# }",
    "impl Missing# for u32 {}",
    "fn fault_#(n: u32) { assert n > # }",
    "enum Fault# { A, A }",
    "@missing_#",
    "fn fault_#(",
];

fn break_a_line(r: &mut Rng, lines: &mut Vec<String>) {
    let opens = |l: &str| l == "{" || l == "    {" || l.ends_with('{') && l.trim_start().trim_start_matches("pub ").starts_with("fn ");
    let whole: Vec<usize> = (0..lines.len()).filter(|i| !lines[*i].contains(FAULT) && !lines[*i].trim().is_empty()).collect();
    if whole.is_empty() {
        return;
    }
    let written = |r: &mut Rng, all: &[&str]| all[r.below(all.len())].replace('#', &r.below(4).to_string());
    let bodies: Vec<usize> = whole.iter().copied().filter(|i| opens(&lines[*i])).collect();
    match r.below(10) {
        0..5 if !bodies.is_empty() => {
            let at = bodies[r.below(bodies.len())];
            let fault = written(r, &FAULTS_IN_A_BODY);
            lines.insert(at + 1, format!("        {fault} {FAULT}"));
        }
        5 => {
            let starts: Vec<usize> = whole.iter().copied().filter(|i| (*i == 0 || lines[i - 1].is_empty()) && !lines[*i].starts_with([' ', '}'])).collect();
            let at = if starts.is_empty() { 0 } else { starts[r.below(starts.len())] };
            let fault = written(r, &FAULTS_BESIDE_ITEMS);
            lines.insert(at, format!("{fault} {FAULT}"));
        }
        6 => {
            let inside: Vec<usize> = whole.iter().copied().filter(|i| lines[*i].starts_with("    ")).collect();
            let at = r.pick(if inside.is_empty() { &whole } else { &inside });
            lines[at].insert_str(0, FAULT);
        }
        kind => {
            let is_head = |l: &str| ["fn ", "requires", "ensures", "invariant", "impl", "trait", "struct", "enum"].iter().any(|w| l.contains(w));
            let heads: Vec<usize> = whole.iter().copied().filter(|i| kind != 9 || is_head(&lines[*i])).collect();
            let at = r.pick(if heads.is_empty() { &whole } else { &heads });
            let line = lines[at].clone();
            let mut changes: Vec<(usize, usize, String)> = words(&line).into_iter().filter_map(|(lo, hi)| Some((lo, hi, replacement(r, &line[lo..hi])?))).filter(|(lo, hi, new)| line[*lo..*hi] != **new).collect();
            changes.extend(words(&line).into_iter().filter(|w| line[w.0..w.1].starts_with(|c: char| c.is_alphabetic())).map(|(lo, hi)| (lo, hi, format!("{}x", &line[lo..hi]))));
            if changes.is_empty() {
                lines[at].insert_str(0, FAULT);
                return;
            }
            let (lo, hi, new) = &changes[r.below(changes.len())];
            lines[at] = format!("{}{new}{} {FAULT}{line}", &line[..*lo], &line[*hi..]);
        }
    }
}

fn break_or_repair(r: &mut Rng, sources: &mut Sources) {
    let mut files: Vec<Vec<String>> = sources.iter().map(|s| s.1.split('\n').map(str::to_owned).collect()).collect();
    let faults: Vec<(usize, usize)> = files.iter().enumerate().flat_map(|(f, lines)| lines.iter().enumerate().filter(|(_, l)| l.contains(FAULT)).map(move |(i, _)| (f, i))).collect();
    if faults.is_empty() {
        for _ in 0..r.range(2, 4) {
            let file = r.below(files.len());
            break_a_line(r, &mut files[file]);
        }
    } else if r.chance(8) {
        let file = r.below(files.len());
        break_a_line(r, &mut files[file]);
    } else {
        let (file, at) = r.pick(&faults);
        let before = files[file][at].split_once(FAULT).unwrap().1.to_owned();
        if before.is_empty() { _ = files[file].remove(at) } else { files[file][at] = before };
    }
    sources.iter_mut().zip(files).for_each(|(s, lines)| s.1 = lines.join("\n"));
}

fn with_faults(seed: usize, mut sources: Sources) -> Sources {
    if seed % 4 != 0 {
        break_or_repair(&mut Rng::new(seed as u64 ^ 0xfa), &mut sources);
    }
    sources
}

struct Change {
    what: &'static str,
    source: &'static str,
    before: &'static str,
    after: &'static str,
}

const CHANGES: [Change; 15] = [
    Change { what: "whether a function that is called needs a law to give a value", source: "struct Near { x: i32, y: i32 }\nimpl Eq for Near {\n    fn eq(self, o: Near) -> bool { self.x == o.x || self.y == o.y }\n}\nfn stops<T: Eq>(a: T, b: T, c: T) -> usize {\n    let all = [1usize, 2]\n    all[@@]\n}\n@noinline\nfn word(a: Near, b: Near, c: Near, v: usize) -> usize\n    requires v == 0\n    ensures result == 7\n{\n    var n = 0usize\n    for i in 0..3 { n = n +% i }\n    let _ = stops(a, b, c)\n    7\n}\nghost fn known(a: Near, b: Near, c: Near) {\n    assert word(a, b, c, 0) == 7\n}\n", before: "1", after: "if a == b && b == c && !(a == c) { 100 } else { 1 }" },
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

fn is_only_reused_while_the_same(dir: &Path, what: &str, texts: &[Sources; 2]) -> [[Built; 2]; 2] {
    std::fs::create_dir_all(dir).unwrap();
    [&["check"][..], &["build", "--release", "--target=x86_64-linux", "--all"]].map(|how| {
        let clean = [0, 1].map(|i| {
            save(dir, &texts[i]);
            build(dir, how, "--no-cache", "clean")
        });
        assert!(clean[0] != clean[1], "{what}: nothing differs\n{}", clean[0].describe());
        for step in [0, 1, 0, 0, 1, 1, 0] {
            save(dir, &texts[step]);
            let reused = build(dir, how, "--cache=store", "program");
            assert!(reused == clean[step], "{what}: {how:?}\nincremental: {}\nclean: {}", reused.describe(), clean[step].describe());
        }
        clean
    })
}

#[test]
fn a_proof_is_only_reused_while_everything_it_rests_on_is_the_same() {
    let root = fresh("proofs-reused");
    par_for(CHANGES.len(), 1, |i| {
        let Change { what, source, before, after } = &CHANGES[i];
        let texts = [before, after].map(|part| vec![("main.dream".into(), source.replace("@@", part) + "\nfn main() {}\n")]);
        is_only_reused_while_the_same(&root.join(i.to_string()), what, &texts);
    });
    remove(&root);
}

#[test]
fn a_value_goes_behind_a_trait_only_while_its_impl_in_another_file_allows_it() {
    let root = fresh("behind-another-file");
    let main = "use rows.{Sure, Three}\nstruct Near { x: i32 }\nimpl Eq for Near {\n    fn eq(self, o: Near) -> bool { self.x <= o.x && o.x <= self.x + 1 }\n}\nfn ask(mut what: any Sure) -> usize { what.sure() }\nfn asked() -> usize {\n    var three = Three { a: Near { x: 1 }, b: Near { x: 2 }, c: Near { x: 3 }, n: 0 }\n    ask(mut three)\n}\nfn main() { let _ = asked() }\n";
    let rows = |bound: &str, ensures: &str| format!("pub struct Three<T> {{ pub a: T, pub b: T, pub c: T, pub n: usize }}\npub trait Sure {{\n    fn sure(mut self) -> usize\n        ensures {ensures}\n    ghost fn most(self) -> usize\n}}\nimpl<T{bound}> Sure for Three<T> {{\n    fn sure(mut self) -> usize {{\n        self.n = 1\n        self.n\n    }}\n    ghost fn most(self) -> usize {{ 1 }}\n}}\n");
    let (asked, nobody_can) = ("result < 2", "result < 2 && result <= old(self).most()");
    for (i, (what, before, after)) in [("the bound of an impl", ("", nobody_can), (": Eq", nobody_can)), ("what a method ensures", (": Eq", asked), (": Eq", nobody_can))].into_iter().enumerate() {
        let texts = [before, after].map(|(bound, ensures)| vec![("main.dream".into(), main.into()), ("rows.dream".into(), rows(bound, ensures))]);
        for clean in is_only_reused_while_the_same(&root.join(i.to_string()), what, &texts) {
            assert!(!clean[0].describe().contains("E0701") && clean[1].describe().contains("E0701"), "{what}\n{}\n{}", clean[0].describe(), clean[1].describe());
        }
    }
    remove(&root);
}

#[test]
fn what_rests_on_a_faulty_function_is_looked_at_again_when_that_is_repaired() {
    let root = fresh("looked-at-again");
    let source = |field: &str| format!("trait Sized {{ ghost fn weight(self) -> i64 }}\ntrait Steps {{ ghost fn steps(self, n: usize) -> i64 }}\nstruct Leaf {{ n: i32 }}\nstruct Grows {{ n: i32 }}\nghost fn again<A: Sized>(a: A) -> i64 {{ a.weight() + 1 }}\nghost fn counted<A: Steps>(a: A, n: usize) -> i64 {{ if n == 0 {{ 0 }} else {{ a.steps(n - 1) + 1 }} }}\nimpl Sized for Leaf {{ ghost fn weight(self) -> i64 {{ again(self) }} }}\nimpl Sized for Grows {{ ghost fn weight(self) -> i64 {{ again(Leaf {{ {field}: 3 }}) }} }}\nimpl Steps for Leaf {{ ghost fn steps(self, n: usize) -> i64 {{ counted(self, n + 1) }} }}\nfn main() {{}}\n");
    for how in MODES {
        let clean = ["n", "gone"].map(|field| {
            save(&root, &vec![("main.dream".into(), source(field))]);
            build(&root, how, "--no-cache", "clean")
        });
        assert!(clean[0].describe().contains("`counted` terminates") && !clean[1].describe().contains("`counted` terminates"), "{}\n{}", clean[0].describe(), clean[1].describe());
        for step in [1, 0, 1, 1, 0, 0] {
            save(&root, &vec![("main.dream".into(), source(["n", "gone"][step]))]);
            let reused = build(&root, how, "--cache=store", "program");
            assert!(reused == clean[step], "{how:?}\nincremental: {}\nclean: {}", reused.describe(), clean[step].describe());
            wait_for_new_states(&root);
        }
        remove(&root);
        std::fs::create_dir_all(&root).unwrap();
    }
    remove(&root);
}

const RESTS: &str = "edits-rests";

fn functions_that_rest_on_others(seed: usize) -> Sources {
    let mut r = Rng::new(seed as u64 ^ 0x4e57);
    let count = r.range(4, 12) as usize;
    let mut text = String::from("struct P { n: usize }\nimpl P {\n    fn at(self) -> usize { 2 }\n    fn own(self) -> usize { self.n % 9 }\n}\nconst TOP: usize = 7\n\n");
    let mut asked = String::new();
    for i in 0..count {
        let lower = |r: &mut Rng| match r.below(6) {
            0 if i > 0 => format!("at{}(n)", r.below(i)),
            1 if i > 0 => format!("at{}(n) / 2", r.below(i)),
            2 => "P { n }.at()".to_owned(),
            3 => "P { n }.own()".to_owned(),
            4 => "TOP".to_owned(),
            _ => r.below(9).to_string(),
        };
        let (body, marks) = (lower(&mut r), if r.chance(50) { "@noinline\n" } else { "" });
        let says = if r.chance(20) { "\n    ensures result < 9\n" } else { " " };
        text += &format!("{marks}fn at{i}(n: usize) -> usize{says}{{ {body} }}\n@noinline\nfn picked{i}(xs: [u32; 9], n: usize) -> u32 {{ xs[at{i}(n)] }}\n\n");
        asked += &format!(" +% picked{i}(xs, k)");
    }
    text += &format!("@noinline\nfn own(k: usize) -> usize {{ k }}\n\nfn main()\n    needs Out\n{{\n    let xs = [1u32, 2, 3, 4, 5, 6, 7, 8, 9]\n    let k = own(1)\n    Out.println(\"{{0u32{asked}}}\")\n}}\n\ntest \"t\" {{ assert own(1) == 1 }}\n");
    vec![("main.dream".into(), text)]
}

fn edit_what_others_rest_on(r: &mut Rng, sources: &mut Sources) {
    let text = &mut sources[0].1;
    let bodies: Vec<(usize, usize)> = text.match_indices("usize { ").map(|(at, m)| at + m.len()).chain(text.match_indices("\n{ ").map(|(at, m)| at + m.len())).chain(text.match_indices("TOP: usize = ").map(|(at, m)| at + m.len())).map(|at| (at, at + text[at..].find([' ', '\n']).unwrap())).collect();
    let (from, to) = r.pick(&bodies);
    if text[from..to].bytes().all(|b| b.is_ascii_digit()) {
        let n = if r.chance(30) { r.range(9, 999_999) as usize } else { r.below(9) };
        text.replace_range(from..to, &n.to_string());
    } else if r.chance(50) {
        text.insert_str(from, if r.chance(50) { "9 + " } else { "0 + " });
    } else {
        let (old, new) = r.pick(&[("self.n % 9", "self.n % 90"), ("self.n % 90", "self.n % 9"), ("n) / 2 }", "n) * 2 }"), ("n) * 2 }", "n) / 2 }")]);
        *text = text.replacen(old, new, 1);
    }
}

#[test]
fn builds_after_edits_of_what_a_proof_rests_on_equal_clean_builds() {
    campaign(RESTS, 48, 10, &MODES, edit_what_others_rest_on, functions_that_rest_on_others);
}

const KEEPS_ITS_WORD: &[(&str, &[&str])] = &[
    ("struct Reads { n: usize }\nimpl In for Reads {\n    @noinline\n    fn read(mut self, mut into: [u8]) -> usize { @@ }\n    fn read_line(mut self, mut line: String) -> bool needs Alloc { false }\n}\n", &["min(self.n, into.len)", "self.n", "if self.n < into.len { self.n } else { 0 }", "into.len + 1", "into.len"]),
    ("struct Draws { n: u64 }\nimpl Rand for Draws {\n    fn next(mut self) -> u64 { self.n }\n    @noinline\n    fn below(mut self, limit: u64) -> u64 { @@ }\n}\n", &["limit - 1", "self.n", "self.n % limit", "limit", "0"]),
    ("struct Finds { n: usize }\nimpl Pattern for Finds {\n    fn matches_in(self, text: str) -> Iter<(usize, usize)> { [(0usize, 0usize)].into_iter() }\n    @noinline\n    fn find_in(self, text: str) -> Option<(usize, usize)> { @@ }\n    fn rfind_in(self, text: str) -> Option<(usize, usize)> { None }\n    fn prefix_len(self, text: str) -> Option<usize> { None }\n    fn suffix_len(self, text: str) -> Option<usize> { None }\n}\n", &["None", "Some((0, self.n))", "Some((0, text.len))", "Some((text.len, 0))"]),
];
const RELIES_ON_A_WORD: &[&str] = &[
    "    { provide In = Reads { n: far(40) }\n      var into = [7u8; 4]\n      let n = In.read(mut into)?\n      if n > 0 { Out.println(\"{into[n - 1]}\") } }\n",
    "    { provide In = Reads { n: far(0) }\n      Out.println(\"{In.read_all()?.as_str().len}\") }\n",
    "    { var s = Reads { n: far(2) }\n      var into = [7u8; 4]\n      Out.println(\"{s.read(mut into)}\") }\n",
    "    { provide Rand = Draws { n: far(3) as u64 }\n      let xs = [1u32, 2, 3, 4]\n      Out.println(\"{xs[Rand.below(4) as usize]}\") }\n",
    "    { provide Rand = Draws { n: far(3) as u64 }\n      Out.println(\"{Rand.between(0, 5)}\") }\n",
    "    { let n = if \"abc\".find(Finds { n: far(2) }) is Some(i) { i } else { 0 }\n      Out.println(\"{n}\") }\n",
    "    Out.println(\"{first(Finds { n: far(1) }, \"abc\").len}\")\n",
];

fn programs_that_give_std_their_word(seed: usize) -> Sources {
    let mut r = Rng::new(seed as u64 ^ 0x0a7b);
    let mut text = String::from("use std.os.IoError\nuse std.str.Pattern\n\n");
    for (item, bodies) in KEEPS_ITS_WORD {
        text += &item.replace("@@", if r.chance(40) { bodies[0] } else { r.pick(bodies) });
    }
    text += "@noinline\nfn far(n: usize) -> usize { n }\n@noinline\nfn first<Q: Pattern>(q: Q, text: str) -> str { if q.find_in(text) is Some(r) { text[r.0..r.1] } else { \"\" } }\n\nfn main() needs Out, Alloc fails IoError {\n    Out.println(\"-\")\n}\n\ntest \"t\" { assert far(1) == 1 }\n";
    let mut sources = vec![("main.dream".into(), text)];
    if r.chance(30) {
        change_who_relies_on_a_word(&mut r, &mut sources);
    }
    sources
}

fn change_who_relies_on_a_word(r: &mut Rng, sources: &mut Sources) {
    let text = &mut sources[0].1;
    if r.chance(35) {
        let (item, bodies) = r.pick(KEEPS_ITS_WORD);
        let head = &item[..item.find("@@").unwrap()];
        let from = text.find(head).unwrap() + head.len();
        let to = from + text[from..].find(" }\n").unwrap();
        text.replace_range(from..to, r.pick(bodies));
        return;
    }
    let used: Vec<&str> = RELIES_ON_A_WORD.iter().copied().filter(|u| text.contains(u)).collect();
    if !used.is_empty() && r.chance(45) {
        *text = text.replacen(r.pick(&used), "", 1);
    } else {
        *text = text.replacen("    Out.println(\"-\")\n", &format!("    Out.println(\"-\")\n{}", r.pick(RELIES_ON_A_WORD)), 1);
    }
}

#[test]
fn builds_after_edits_of_who_relies_on_a_word_given_to_std_equal_clean_builds() {
    campaign("edits-words", 48, 10, &MODES, change_who_relies_on_a_word, programs_that_give_std_their_word);
}

const CIRCLES: &str = "edits-circles";

fn another_call(r: &mut Rng, ghosts: usize) -> String {
    let n = r.pick(&["n", "n", "n - 1", "n - 1", "n - 1"]);
    let to = r.below(ghosts);
    match r.below(8) {
        0 => format!("One {{ k: n }}.tells({n})"),
        1 => format!("Two {{ k: n }}.tells({n})"),
        2 => format!("told(Two {{ k: n }}, {n})"),
        3 => format!("far0({n})"),
        4 => "n".to_owned(),
        _ => format!("g{to}({n})"),
    }
}

fn ghosts_that_call_each_other(seed: usize) -> Sources {
    let mut r = Rng::new(seed as u64 ^ 0xc19c1e);
    let (ghosts, far) = (r.range(2, 9) as usize, [2, 30, 230][r.below(3)]);
    let is_right = r.chance(70);
    let call = |r: &mut Rng, ghosts: usize| if is_right { another_call(r, ghosts).replace("(n)", "(n - 1)") } else { another_call(r, ghosts) };
    let mut text = String::from("trait Tells { ghost fn tells(self, n: u32) -> u32 }\nstruct One { k: u32 }\nstruct Two { k: u32 }\n");
    for of in ["One", "Two"] {
        text += &format!("impl Tells for {of} {{\n    ghost fn tells(self, n: u32) -> u32 {{ if n == 0 {{ 0 }} else {{ {} ^ 1 }} }}\n}}\n", call(&mut r, ghosts));
    }
    text += "ghost fn told<T: Tells>(x: T, n: u32) -> u32 { x.tells(n) }\n";
    for i in 0..ghosts {
        text += &format!("ghost fn g{i}(n: u32) -> u32 {{ if n == 0 {{ {i} }} else {{ {} ^ {i} }} }}\n", call(&mut r, ghosts));
    }
    (0..far).for_each(|i| text += &format!("ghost fn far{i}(n: u32) -> u32 {{ far{}(n) }}\n", i + 1));
    text += &format!("ghost fn far{far}(n: u32) -> u32 {{ if n == 0 {{ 0 }} else {{ {} ^ 2 }} }}\n", call(&mut r, ghosts));
    if r.chance(50) {
        text = text.replace("ghost fn", "fn") + "fn asked(n: u32) -> u32\n    ensures result == g0(n)\n{\n    g0(n)\n}\nfn main() {}\n";
    } else {
        text += "ghost fn known()\n    ensures g0(0) == 0\n{}\nfn main() { assert g0(0) == 0 by known() }\n";
    }
    text += "\ntest \"t\" { assert 1 == 1 }\n";
    vec![("main.dream".into(), text)]
}

fn edit_whom_a_ghost_calls(r: &mut Rng, sources: &mut Sources) {
    let text = &mut sources[0].1;
    let calls: Vec<(usize, usize)> = text.match_indices("else { ").map(|(at, m)| at + m.len()).map(|at| (at, at + text[at..].find(" ^ ").unwrap())).collect();
    let (from, to) = r.pick(&calls);
    let ghosts = text.matches("fn g").count();
    text.replace_range(from..to, &another_call(r, ghosts));
}

#[test]
fn builds_after_edits_that_close_and_open_circles_equal_clean_builds() {
    campaign(CIRCLES, 48, 10, &MODES_OF_CIRCLES, edit_whom_a_ghost_calls, ghosts_that_call_each_other);
}

const MODES_OF_CIRCLES: [&[&str]; 3] = [&["check"], &["check", "--check-proofs"], &["build", "--release", "--target=x86_64-linux"]];

#[test]
fn the_proofs_of_a_build_that_keeps_no_state_do_not_outlive_what_they_rest_on() {
    let root = fresh("proofs-without-a-state");
    let source = |index: &str| format!("struct P {{ n: usize }}\nimpl P {{\n    fn at(self) -> usize {{ {index} }}\n}}\n@noinline\nfn picked(xs: [u32; 3], p: P) -> u32 {{ xs[p.at()] }}\n@noinline\nfn own(n: usize) -> P {{ P {{ n }} }}\nfn main() needs Out {{\n    let a = [1u32, 2, 3]\n    Out.println(\"{{picked(a, own(1))}}\")\n}}\ntest \"t\" {{ assert own(1).n == 1 }}\n");
    let how = ["build", "--release", "--target=x86_64-linux"];
    let clean = ["2", "9999999"].map(|index| {
        save(&root, &vec![("main.dream".into(), source(index))]);
        build(&root, &how, "--no-cache", "clean")
    });
    for (i, first) in [&["build", "--release", "--target=x86_64-linux", "--emit=thir"][..], &["build", "--release", "--emit=ir"], ORDERS, &["test", "--fuzz"], &["test", "--release"], COVERAGE, &["check", "--leaks"], &["build", "--release", "--validate", "--target=x86_64-linux"], &["build", "--release", "--target=wasm32-wasi"]].into_iter().enumerate() {
        let store = format!("--cache=store-{i}");
        save(&root, &vec![("main.dream".into(), source("2"))]);
        let made = command(&COMPILER, &root, first).args([&store, "main.dream"]).args((first[0] == "build").then_some(["-o", "first"]).into_iter().flatten()).output().unwrap();
        assert!(made.status.success(), "{first:?}: {}", String::from_utf8_lossy(&made.stderr));
        for step in [0, 1, 0, 1] {
            save(&root, &vec![("main.dream".into(), source(["2", "9999999"][step]))]);
            let reused = build(&root, &how, &store, "program");
            assert!(reused == clean[step], "after {first:?}\nincremental: {}\nclean: {}", reused.describe(), clean[step].describe());
        }
    }
    remove(&root);
}

#[test]
fn builds_after_edits_of_several_modules_equal_clean_builds() {
    campaign("edits-modules", 32, 16, &MODES, in_a_file(edit), |_| several_modules());
}

#[test]
fn builds_after_edits_of_packages_equal_clean_builds() {
    campaign("edits-packages", 24, 12, &MODES, in_a_file(edit), |_| a_program_with_packages());
    let in_modules = |r: &mut Rng, sources: &mut Sources| {
        let (mut modules, others): (Sources, Sources) = std::mem::take(sources).into_iter().partition(|s| s.0.ends_with(".dream"));
        edit_items(r, &mut modules);
        modules.extend(others);
        *sources = modules;
    };
    let quick = campaign("edits-packages-items", 24, 12, &ITEM_MODES, in_modules, |_| a_program_with_packages());
    assert!(quick > 0.5, "{quick}");
}

#[test]
fn an_impl_for_another_name_of_a_type_is_felt_when_that_name_changes() {
    let root = fresh("other-names");
    let source = |same: &str| format!("trait Count {{\n    type One\n    fn count(self) -> u32\n}}\nstruct Twice {{ a: u32 }}\nstruct Held {{ kept: Twice }}\ntrait Holds {{ type Kept }}\nimpl Holds for Held {{ type Kept = {same} }}\n{same_type}\nimpl Count for Same {{\n    type One = u8\n    fn count(self) -> u32 {{ 7 }}\n}}\nimpl Holds for Held.Kept {{ type Kept = u16 }}\nfn main() needs Out {{\n    let x: Twice.One = 3\n    let y: Twice.Kept = 4\n    Out.println(\"{{x}} {{y}} {{Twice {{ a: 1 }}.count()}}\")\n}}\n", same_type = if same == "Twice" { "type Same = Twice" } else { "struct Same { a: u32 }" });
    let files = |same: &str| vec![("main.dream".to_owned(), source(same))];
    let mut seen = vec![];
    for same in ["Twice", "Same", "Twice"] {
        save(&root, &files(same));
        let clean = build(&root, &["check"], "--no-cache", "clean");
        let after = build(&root, &["check"], "--cache=store", "program");
        assert!(clean == after, "{same}\nafter: {}\nclean: {}", after.describe(), clean.describe());
        seen.push(clean.code);
    }
    assert_eq!(seen, [Some(0), Some(1), Some(0)]);
    remove(&root);
}

const GIVERS: [(&str, &[&str]); 4] = [
    ("dream.toml", &["[dependencies]\np = { path = \"p\" }\nq = { path = \"q\" }\n"]),
    ("q/dream.toml", &["[package]\nname = \"q\"\nversion = \"0.1.0\"\n"]),
    ("p/dream.toml", &["[package]\nname = \"p\"\nversion = \"0.1.0\"\n\n[dependencies]\nq = { path = \"../q\" }\n"]),
    ("shapes.dream", &["use q.Twice\n\npub type Handed = Twice<u16>\npub struct Own { pub n: u32 }\n"]),
];

const PLACES_OF_GIVERS: [(&str, &[&str]); 21] = [
    ("q/src/q.dream", &["pub trait First { type One  fn count(self) -> u8 { 1 } }", "pub trait First { type One  type Two  fn count(self) -> u8 { 1 } }", "pub trait First { type Two  fn count(self) -> u8 { 2 } }", "pub struct First {}"]),
    ("q/src/q.dream", &["pub trait Second { type Two }", "pub trait Second { type One }", "pub trait Second { type One = u64 }", "trait Second { type One }"]),
    ("q/src/q.dream", &["pub trait Turned<T> { type Out }", "pub trait Turned<T> { type One }"]),
    ("q/src/q.dream", &["pub struct Twice<A> { pub a: A }\npub type Same<A> = Twice<A>", "pub struct Twice<A> { pub a: A }\npub struct Same<A> { pub a: A }"]),
    ("q/src/q.dream", &["impl<A> First for Twice<A> { type One = A }", "impl<A> First for Twice<A> { type One = u8 }", "impl<A: Copy> First for Twice<A> { type One = A  type Two = u16 }", "impl First for Twice<u16> { type Two = u32 }", "impl<A> First for Same<A> { type One = u32 }", "impl<A> First for Twice<A> { type One = A }\nimpl First for u16 { type One = u8 }\nimpl Turned<u32> for u16.One { type Out = u8 }", "fn none_1() {}"]),
    ("q/src/q.dream", &["fn none_2() {}", "impl<A> Second for Twice<A> { type One = u64 }", "impl<A> Second for Twice<A> { type Two = A }", "impl<A> Second for Twice<A> {}"]),
    ("q/src/q.dream", &["fn none_3() {}", "impl<A> Turned<u8> for Twice<A> { type Out = A }", "impl<A> Turned<u8> for Twice<A> { type One = u32 }", "impl<T> Turned<T> for Twice<u16> { type Out = u64 }"]),
    ("q/src/q.dream", &["fn none_4() {}", "impl First for u32 { type One = u8 }", "impl First for u32 { type One = u16  type Two = u8 }", "impl<T> Second for T { type Two = u32 }"]),
    ("p/src/p.dream", &["use std.intrinsics.size_of\nuse q.Twice\nuse q.Turned", "use std.intrinsics.size_of\nuse q.Twice\nuse q.First", "use std.intrinsics.size_of\nuse q.Twice\nuse q.Second as Other"]),
    ("p/src/p.dream", &["pub struct Kept { pub n: u32 }", "pub struct Kept { pub n: Twice<u16>.One }"]),
    ("p/src/p.dream", &["pub trait Third { type Three }", "pub trait Third { type One }"]),
    ("p/src/p.dream", &["impl Third for Twice<Kept> { type Three = u8 }", "impl Third for Twice<Kept> { type One = u8 }", "fn none_5() {}", "impl Third for u32 { type One = Twice<u8>.One }"]),
    ("p/src/p.dream", &["pub fn size() -> usize { size_of<Twice<u16>.One>() }", "pub fn size() -> usize { size_of<Twice<Kept>.One>() }", "pub fn size() -> usize { 3 }"]),
    ("p/src/p.dream", &["pub macro sized(input: Tokens) -> Code { quote { fn written() -> usize { size_of<Twice<u16>.One>() } } }", "pub macro sized(input: Tokens) -> Code { quote { fn written() -> usize { size_of<$input.One>() } } }"]),
    ("main.dream", &["use q.Twice\nuse q.Turned", "use q.Twice\nuse q.First", "use q.Twice\nuse q.Second", "use q.Twice\nuse q.First as Named", "use q.Twice\nuse q.{First, Second}"]),
    ("main.dream", &["use p.{Kept, size, sized}\nuse std.intrinsics.size_of\nuse q\nuse shapes\nuse shapes.{Handed, Own}\n\nsized! { Twice<u16> }\n"]),
    ("main.dream", &["fn none_6() {}", "impl q.First for Own { type One = u8 }", "impl q.First for Own { type One = Twice<u16>.One }", "impl q.Second for shapes.Own { type One = u16 }", "impl q.Turned<Own> for u32 { type One = u16 }"]),
    ("main.dream", &["struct Held { x: Twice<u16>.One }", "struct Held { x: Twice<Twice<u8>>.One.One }", "struct Held { x: u32.One }", "struct Held { x: Own.One }"]),
    ("main.dream", &["type Name<T> = Twice<T>.One", "type Name<T> = Handed.One", "type Name<T> = Twice<T>.Two"]),
    ("main.dream", &["fn part(x: Handed.One) -> usize { size_of<Handed.One>() }", "fn part(x: u32.One) -> usize { size_of<u32.One>() }", "fn part<T>(x: Twice<T>.One) -> usize { size_of<Twice<T>.One>() }", "fn part(x: Own.One) -> usize { size_of<Own.One>() }"]),
    ("main.dream", &["fn main() needs Out { Out.println(\"{size()} {written()} {size_of<Held>()} {size_of<Name<u8>>()}\") }", "fn main() needs Out { let x: Twice<u16>.One = 7; Out.println(\"{x} {part(x)} {size_of<Held>()}\") }", "fn main() needs Out { let x: Twice<u16>.Out = 7; Out.println(\"{x} {size_of<Name<u16>>()}\") }", "fn main() needs Out { let x = Twice { a: 1u16 }.count(); Out.println(\"{x} {size()}\") }", "fn main() needs Out { let x: u32.One = 7; Out.println(\"{x} {part(x)} {size()}\") }"]),
];

const STARTS_OF_GIVERS: [&[(usize, usize)]; 6] = [&[], &[(1, 1), (5, 1), (8, 1), (14, 1)], &[(4, 4)], &[(7, 1), (17, 2), (19, 1), (20, 4)], &[(16, 1), (17, 3)], &[(4, 5)]];

fn a_program_with_givers(seed: usize) -> Sources {
    let start = STARTS_OF_GIVERS[seed % STARTS_OF_GIVERS.len()];
    let mut sources: Sources = GIVERS.iter().map(|(file, text)| (file.to_string(), text[0].to_owned())).collect();
    for (i, (file, ways)) in PLACES_OF_GIVERS.into_iter().enumerate() {
        let way = ways[start.iter().find(|x| x.0 == i).map_or(0, |x| x.1)];
        match sources.iter_mut().find(|s| s.0 == file) {
            Some(s) => s.1 += &format!("{way}\n"),
            None => sources.push((file.to_owned(), format!("{way}\n"))),
        }
    }
    sources
}
fn edit_givers(r: &mut Rng, sources: &mut Sources) {
    loop {
        let (file, ways) = PLACES_OF_GIVERS[r.below(PLACES_OF_GIVERS.len())];
        let way = ways[r.below(ways.len())];
        let text = &mut sources.iter_mut().find(|s| s.0 == file).unwrap().1;
        let had = ways.iter().find(|w| text.contains(&format!("{w}\n"))).unwrap();
        if *had != way {
            *text = text.replacen(&format!("{had}\n"), &format!("{way}\n"), 1);
            return;
        }
    }
}

#[test]
fn builds_after_edits_of_impls_that_give_a_type_equal_clean_builds() {
    campaign("edits-givers", 100, 16, &ITEM_MODES, edit_givers, a_program_with_givers);
}

#[test]
fn builds_after_edits_of_names_that_several_modules_have_equal_clean_builds() {
    let quick = campaign("edits-names", 24, 16, &ITEM_MODES, edit_names, |i| modules_with_the_same_names(i % 3 == 0));
    assert!(quick > 0.4, "{quick}");
    let in_modules = |r: &mut Rng, sources: &mut Sources| {
        let (mut modules, others): (Sources, Sources) = std::mem::take(sources).into_iter().partition(|s| s.0.ends_with(".dream"));
        edit_names(r, &mut modules);
        modules.extend(others);
        *sources = modules;
    };
    campaign("edits-names-packages", 16, 12, &ITEM_MODES, in_modules, |_| packages_with_the_same_names());
}

#[test]
fn an_edit_that_asks_for_the_least_of_an_atomic_builds() {
    let text = "use std.alloc.Heap\nuse std.sync.Atomic\n\nfn least(xs: [i32]) -> i32 {\n    provide Alloc = Heap {}\n    let x: Atomic<i32> = Atomic.new(4)\n    for v in xs { x.OF }\n    x.load()\n}\n\nfn main()\n    needs Out\n{\n    Out.println(\"{least([7, 3, 5])}\")\n}\n";
    let dir = fresh("least-of-an-atomic");
    for how in ["--debug", "-O"] {
        for (of, result) in [("add(v)", "19\n"), ("lower_to(v)", "3\n"), ("add(-v)", "-11\n"), ("raise_to(v)", "7\n")] {
            save(&dir, &[("main.dream".into(), text.replace("OF", of))].into_iter().collect());
            let built = command(&COMPILER, &dir, &["build", how, "--cache=store", "main.dream", "-o", "program"]).env("DREAM_SHOW_EVERY_CRASH", "1").env("DREAM_COMPARES_ANSWERS", "1").output().unwrap();
            assert!(built.status.success(), "{how} {of}: {}", String::from_utf8_lossy(&built.stderr));
            assert_eq!(String::from_utf8(Command::new(dir.join("program")).output().unwrap().stdout).unwrap(), result, "{how} {of}");
            wait_for_new_states(&dir);
        }
    }
    remove(&dir);
}

#[test]
fn an_edit_reaches_what_a_macro_of_another_module_wrote() {
    let sources = modules_with_the_same_names(true);
    let dir = fresh("names-in-macros");
    save(&dir, &sources);
    let check = |cache: &str| String::from_utf8(command(&COMPILER, &dir, &["check", cache, "main.dream"]).output().unwrap().stderr).unwrap();
    assert!(!check("--cache=store").contains("error"));
    wait_for_new_states(&dir);
    let edited: Sources = sources.iter().map(|(file, text)| (file.clone(), if file == "shapes.dream" { text.replace("fn grow(n: u32)", "fn grow(extra: u32, n: u32)") } else { text.clone() })).collect();
    save(&dir, &edited);
    let (again, clean) = (check("--cache=store"), check("--no-cache"));
    assert!(clean.contains("made.dream:3") && clean.contains("made.dream:7"), "{clean}");
    assert_eq!(again, clean);
    remove(&dir);
}

#[test]
fn an_edit_reaches_a_macro_that_looks_behind_the_types_of_a_field() {
    let told = "use std.macros.{Code, Item, Module, Tokens, Type}\n\ncomptime fn shown(t: Type) -> String {\n    var s: String = \"{t.module}.{t.name}\"\n    for f in t.fields { s.push_str(\" {f.name}: {f.ty.name}\") }\n    for v in t.variants { s.push_str(\" {v.name}\") }\n    for a in t.args { s.push_str(\" <{shown(a)}>\") }\n    s\n}\n\ncomptime fn about(i: Item) -> String {\n    var s: String = \"\"\n    for f in i.fields { s.push_str(\"{f.name} = {shown(f.ty)}; \") }\n    s\n}\n\npub macro told(input: Tokens) -> Code {\n    var s: String = \"\"\n    for i in Module.here().items() { if i.name == \"Outer\" { s.push_str(about(i)) } }\n    Code.str(s)\n}\n\npub macro noted(args: Tokens, item: Item) -> Code {\n    let s = about(item)\n    quote { pub fn as_attribute() -> str { $s } }\n}\n";
    let held = "use passing.{Inner, Row}\nuse std.map.Map\nuse told.{noted, told}\n\n@noted\npub struct Outer {\n    a: Inner\n    b: Map<u32, Vec<Vec<Inner>>>\n    c: Vec<Row>\n}\n\npub fn said() -> str { told! {} }\n";
    let main = "use held\n\nfn main()\n    needs Out\n{\n    Out.println(\"{held.said()}\")\n    Out.println(\"{held.said() == held.as_attribute()}\")\n}\n";
    let passing = "use far\nuse near\n\npub use near.Inner\n\npub type Row = near.Row\n";
    let near = "pub struct Inner { hits: u32 }\n\npub enum Row { Empty, Full }\n";
    let far = "pub struct Inner { all: [u32] }\n\npub enum Row { Wide }\n";
    let texts = |held: &str, passing: &str, near: &str, far: &str| [("main", main), ("told", told), ("held", held), ("passing", passing), ("near", near), ("far", far)].map(|(name, text)| (format!("{name}.dream"), text.to_owned())).to_vec();
    let steps = [
        (texts(held, passing, near, far), "a = near.Inner hits: u32; "),
        (texts(held, passing, &near.replace("hits: u32", "hits: u32, more: bool"), far), "<near.Inner hits: u32 more: bool>"),
        (texts(held, passing, &near.replace("hits: u32", "hits: u64"), far), "a = near.Inner hits: u64; "),
        (texts(held, passing, &near.replace("Full", "Full, Half"), far), "<passing.Row Empty Full Half>"),
        (texts(held, &passing.replace("near.Inner", "far.Inner"), near, far), "a = far.Inner all: [u32]; "),
        (texts(held, &passing.replace("near.Inner", "far.Inner"), near, &far.replace("all", "none")), "<far.Inner none: [u32]>"),
        (texts(held, &passing.replace("= near.Row", "= far.Row"), near, far), "Wide>"),
        (texts(&held.replace("passing.{Inner, Row}", "passing.Row\nuse far.Inner"), passing, near, far), "a = far.Inner all: [u32]; "),
        (texts(&held.replace("Vec<Vec<Inner>>>", "Vec<Inner>>"), passing, near, far), "a = near.Inner hits: u32; "),
        (texts(held, passing, near, far), "a = near.Inner hits: u32; "),
    ];
    let dir = fresh("edits-behind-types");
    for how in MODES {
        for (i, (sources, wanted)) in steps.iter().enumerate() {
            save(&dir, sources);
            let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, "--cache=store", "program"));
            assert!(reused == clean && clean.code == Some(0), "{how:?}, step {i}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            if how[0] == "build" && (!how.contains(&"--target=x86_64-linux") || cfg!(all(target_os = "linux", target_arch = "x86_64"))) {
                let said = String::from_utf8(Command::new(dir.join("program")).output().unwrap().stdout).unwrap();
                assert!(said.contains(wanted) && said.ends_with("\ntrue\n"), "{how:?}, step {i}: {said}");
            } else if how[0] == "build" {
                told::skipped(&format!("the run of what {how:?} built"), NO_LINUX);
            }
            wait_for_new_states(&dir);
        }
    }
    remove(&dir);
}

#[test]
fn a_type_of_a_program_changes_nothing_in_a_package() {
    let own = |more: &str| format!("pub enum Kind {{\n    Small\n    Large\n{more}}}\n\nimpl Kind {{\n    pub fn area(self) -> u32 {{\n        match self {{\n            Small => 1\n            _ => 2\n        }}\n    }}\n}}\n\nimpl Display for Kind {{\n    fn fmt(self, mut out: Fmt) {{ out.write(\"{{self.area()}}\") }}\n}}\n\nfn own_area() -> u32 {{ Kind.Large.area() }}\n");
    let mut sources = packages_with_the_same_names();
    let main = sources.iter().position(|s| s.0 == "main.dream").unwrap();
    let text = sources[main].1.replace("{\n    let s", "{\n    Out.println(\"{own_area()}\")\n    let s");
    let dir = fresh("types-beside-packages");
    let mut bodies = |more: &str| {
        sources[main].1 = format!("{text}\n{}", own(more));
        save(&dir, &sources);
        let out = command(&COMPILER, &dir, &["check", "--time", "main.dream"]).output().unwrap();
        let said = String::from_utf8(out.stderr).unwrap();
        assert!(out.status.success(), "{said}");
        wait_for_new_states(&dir);
        said.lines().filter(|l| l.starts_with("check ")).filter_map(|l| l.split(" bodies").next()?.split_whitespace().last()?.parse::<usize>().ok()).sum::<usize>()
    };
    let (all, again) = (bodies(""), bodies("    Huge\n"));
    remove(&dir);
    assert!(all > 15 && again <= 4, "{all} bodies at first, {again} after the edit");
}

#[test]
fn an_edit_of_one_item_that_a_macro_writes_leaves_its_neighbours_alone() {
    let macros = "macro kept(args: Tokens, item: Item) -> Item {\n    let table = Code.ident(\"Of{item.name}\")\n    let name = Code.ident(item.name)\n    item.beside(quote {\n        struct $table {}\n        impl $table {\n            fn answer() -> u64 { $name(3) }\n        }\n    })\n}\n\n";
    let one = |i: usize| format!("@kept\nfn first{i}(n: u64) -> u64 {{\n    n +% {}\n}}\n\n", i + 10);
    let main = |names: &[usize]| format!("fn main()\n    needs Out\n{{\n{}}}\n", names.iter().map(|i| format!("    Out.println(\"{{Offirst{i}.answer()}}\")\n")).collect::<String>());
    let all: Vec<usize> = (0..12).collect();
    let text = |of: &[usize]| format!("{macros}{}{}", of.iter().map(|i| one(*i)).collect::<String>(), main(of));
    let whole = text(&all);
    let steps = [
        (whole.clone(), None),
        (whole.replace("+% 15", "*% 15"), Some(1)),
        (whole.replace("+% 10\n", "*% 10\n").replace("+% 21\n", "*% 21\n"), Some(2)),
        (whole.replace("@kept\nfn first4(n: u64)", "// kept\n@inline\n@kept\nfn first4(n: u64)"), None),
        (whole.replace("{\n    n +% 13\n}", "{ n +% 13 +% 1 }"), Some(2)),
        (text(&all[1..]), None),
        (whole.replace(&one(6), &format!("{}{}", one(20), one(6))), None),
        (whole.replace(&format!("{}{}", one(7), one(8)), &format!("{}{}", one(8), one(7))), Some(4)),
        (whole.replace("n +% 17", "m +% 17"), None),
        (whole.replace("@kept\nfn first9", "@kept fn first9"), None),
        (whole.replace(&one(5), ""), None),
    ];
    let dir = fresh("edits-beside-macros");
    let save = |text: &str| save(&dir, &vec![("main.dream".into(), text.to_owned())]);
    for how in MODES {
        for (i, (text, most)) in steps.iter().enumerate() {
            save(text);
            let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, "--cache=store", "program"));
            assert!(reused == clean, "{how:?}, step {i}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            wait_for_new_states(&dir);
            save(&whole);
            build_with(always_with_a_new_state(&dir), &dir, how, "--cache=store", "program");
            wait_for_new_states(&dir);
            let Some(most) = most.filter(|_| how[0] == "check") else { continue };
            save(text);
            let said = String::from_utf8(command(&COMPILER, &dir, &["check", "--cache=store", "--time", "main.dream"]).output().unwrap().stderr).unwrap();
            let bodies = said.lines().filter(|l| l.starts_with("check ")).filter_map(|l| l.split(" bodies").next()?.split_whitespace().last()?.parse::<usize>().ok()).sum::<usize>();
            assert!(bodies <= most + 1, "step {i}: {bodies} bodies\n{said}");
            wait_for_new_states(&dir);
        }
    }
    remove(&dir);
}

#[test]
fn an_edit_beside_tests_with_parameters_takes_over_the_last_build() {
    const FUNCTIONS: &str = "fn one(k: u8) -> u8 { k }\nfn two() -> u32 { 3 }\n";
    const TESTS: &str = "test \"x\"(k: u8) { assert(one(k) == k) }\n@case(1)\n@case(2)\ntest \"y\"(k: u8) { assert(one(k) == k) }\n";
    const MAIN: &str = "fn main() {}\n";
    let whole = [FUNCTIONS, TESTS, MAIN].concat();
    let first = TESTS.split_inclusive('\n').next().unwrap();
    let after = [
        (whole.replace("fn two", "fn three() -> u32 { 4 }\nfn two"), true),
        (whole.replace("fn two", "fn three() -> u32 { x }\nfn two"), true),
        (whole.replace("u8 { k }", "u8 { 1 }"), true),
        (whole.replacen("== k", "!= k", 1), false),
        (whole.replacen("(k: u8) {", "(k: u8, j: u16) {", 1), false),
        (whole.replace("\"x\"", "\"z\""), false),
        (whole.replace("@case(2)", "@case(2)\n@case(3)"), false),
        (whole.replace("@case(1)", "@case(7)"), false),
        (whole.replace(first, ""), false),
        ([FUNCTIONS, &TESTS[first.len()..], first, MAIN].concat(), false),
        ([first, FUNCTIONS, &TESTS[first.len()..], MAIN].concat(), false),
        (whole.replace(TESTS, ""), false),
    ];
    let dir = fresh("edits-beside-parameters");
    let save = |text: &str| save(&dir, &vec![("main.dream".into(), text.to_owned())]);
    for how in ITEM_MODES {
        for (i, (text, is_quick)) in after.iter().enumerate() {
            for (from, to) in [(&whole, text), (text, &whole)] {
                save(from);
                build_with(always_with_a_new_state(&dir), &dir, how, "--cache=store", "program");
                wait_for_new_states(&dir);
                save(to);
                let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, "--cache=store", "program"));
                assert!(reused == clean, "{how:?}, edit {i}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
                assert!(reused.quick || !is_quick, "{how:?}, edit {i} was built as a whole");
                wait_for_new_states(&dir);
                remove(&dir.join("store"));
            }
        }
    }
    remove(&dir);
}

#[test]
fn each_of_many_tests_runs_under_its_own_name_after_edits_too() {
    const FAILING: [usize; 6] = [0, 63, 64, 127, 128, 149];
    let line = |i: usize| format!("test \"number {i}.\" {{ expect twice({i}) == {} }}\n", if FAILING.contains(&i) { 1 } else { 2 * i });
    let module = |tests: std::ops::Range<usize>| format!("fn twice(a: usize) -> usize {{ a *% 2 }}\n\n{}", tests.map(line).collect::<String>());
    let main = format!("use low\nuse high\n\n{}\nfn main() {{\n    low.nothing()\n    high.nothing()\n}}\n", module(0..40));
    let nothing = "\npub fn nothing() {}\n";
    let whole: Sources = vec![("main.dream".into(), main), ("low.dream".into(), module(40..70) + nothing), ("high.dream".into(), module(70..150) + nothing)];
    let with = |from: String, to: String| -> Sources { whole.iter().map(|(file, text)| (file.clone(), text.replace(&from, &to))).collect() };
    let more: String = (200..270).map(line).collect();
    let edits: [(&str, Sources, Vec<usize>, bool); 6] = [
        ("a body", with(line(100), line(100).replace("== 200", "== 201")), [&FAILING[..], &[100]].concat(), true),
        ("a body on two lines", with(line(3), line(3).replace("{ ", "{\n    ")), FAILING.to_vec(), true),
        ("a test less", with(line(1), String::new()), FAILING.to_vec(), false),
        ("a test more", with(line(45), line(45) + &line(45).replace("45.", "300.").replace("== 90", "== 91")), [&FAILING[..], &[300]].concat(), false),
        ("another group", with(line(45), line(45) + &more), FAILING.to_vec(), false),
        ("a group less", with((70..150).filter(|i| *i != 149).map(line).collect(), String::new()), vec![0, 63, 64, 149], false),
    ];
    let failing = |dir: &Path, sources: &Sources| -> Vec<usize> {
        save(dir, sources);
        let out = command(&COMPILER, dir, &["test", "--debug", "--cache=store", "main.dream"]).output().unwrap();
        let said = String::from_utf8([out.stdout, out.stderr].concat()).unwrap();
        wait_for_new_states(dir);
        let mut all: Vec<usize> = said.lines().filter_map(|l| l.strip_prefix("FAILED number ")?.trim_end_matches('.').parse().ok()).collect();
        all.sort_unstable();
        all
    };
    for (what, edited, wrong, is_quick) in &edits {
        assert!(*edited != whole, "{what}");
        let dir = fresh("edits-beside-many-tests");
        assert_eq!(failing(&dir, &whole), FAILING, "{what}");
        let mut wrong = wrong.clone();
        wrong.sort_unstable();
        assert_eq!(failing(&dir, edited), wrong, "{what}");
        for how in [MODES[0], MODES[2], &["test", "--no-run", "--debug"], &["test", "--no-run", "--release"]] {
            save(&dir, &whole);
            build(&dir, how, "--cache=store", "program");
            wait_for_new_states(&dir);
            save(&dir, edited);
            let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, "--cache=store", "program"));
            assert!(reused == clean, "{what}, {how:?}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            assert!(reused.quick || !is_quick, "{what}, {how:?} was built as a whole");
            wait_for_new_states(&dir);
        }
        remove(&dir);
    }
}

#[test]
fn an_edited_body_reaches_a_macro_that_reads_it_and_no_macro_that_reads_only_names() {
    let text = "use std.macros.{Code, Item, Module, Tokens}\n\nstruct Seen { shade: u64 }\n\nmacro kept(args: Tokens, item: Item) -> Item {\n    let table = Code.ident(\"Of{item.name}\")\n    let name = Code.ident(item.name)\n    let home = item.params[0].ty.unwrap().module\n    let body: String = \"{item.body.unwrap()}\"\n    let made = Code.ident({made})\n    item.beside(quote {\n        struct $table {}\n        struct $made {}\n        impl $table {\n            fn told() -> str { $(Code.str(home)) }\n            fn answer() -> u64 { $name(Seen { shade: 3 }, 4) }\n        }\n    })\n}\n\nmacro items(input: Tokens) -> Code {\n    var all: String = \"\"\n    for i in Module.here().items() { {read} }\n    Code.str(all)\n}\n\n@kept\nfn one(seen: Seen, n: u64) -> u64 {\n    seen.shade * n +% {by}\n}\n\nfn main()\n    needs Out\n{\n    Out.println(\"{Ofone.answer()} {Ofone.told()} {items! {}}\")\n}\n";
    const NAMES: &str = "all.push_str(\"{i.name} \")";
    let reads = [("\"Made\"", NAMES, true), ("\"Made\"", "if i.body is Some(b) { all.push_str(\"{b} \") }", false), ("\"Made{body.len}\"", NAMES, false)];
    let root = fresh("edits-read-by-macros");
    for (k, (made, read, stays)) in reads.into_iter().enumerate() {
        for how in MODES {
            let dir = root.join(format!("{k}-{}", how.join("")));
            std::fs::create_dir_all(&dir).unwrap();
            for by in [1, 22, 333] {
                save(&dir, &vec![("main.dream".into(), text.replace("{made}", made).replace("{read}", read).replace("{by}", &by.to_string()))]);
                let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build_with(always_with_a_new_state(&dir), &dir, how, "--cache=store", "program"));
                assert!(clean.code == Some(0), "{}", clean.describe());
                assert!(reused == clean, "{how:?} of {made}, {read} after {by}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
                assert!(reused.quick || by == 1 || !stays, "{how:?} of {made}, {read} after {by} was built anew");
                wait_for_new_states(&dir);
            }
        }
    }
    remove(&root);
}

#[test]
fn an_edited_type_of_a_constant_reaches_a_macro_that_reads_it() {
    let text = "use std.macros.{Code, Module, Tokens}\n\nmacro types(input: Tokens) -> Code {\n    var all: String = \"\"\n    for i in Module.here().items() { if i.kind == Const { if i.ty is Some(t) { all.push_str(\"{i.name}: {t.text} \") } } }\n    Code.str(all)\n}\n\nconst SIZES: {type} = [{value}]\n\nfn main()\n    needs Out\n{\n    Out.println(\"{types! {}}{SIZES[0]}\")\n}\n";
    let steps = [("[u32; 1]", "1"), ("[u32; 1]", "7"), ("[u64; 1]", "7"), ("[u64; 2]", "7, 8")];
    let root = fresh("edits-type-of-a-constant");
    for how in MODES {
        let dir = root.join(how.join("-"));
        std::fs::create_dir_all(&dir).unwrap();
        for (ty, value) in steps {
            save(&dir, &vec![("main.dream".into(), text.replace("{type}", ty).replace("{value}", value))]);
            let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, "--cache=store", "program"));
            assert!(clean.code == Some(0), "{}", clean.describe());
            assert!(reused == clean, "{how:?}, {ty}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            wait_for_new_states(&dir);
        }
    }
    remove(&root);
}

#[test]
fn a_macro_that_reads_the_uses_is_asked_again_when_one_of_them_changes() {
    let asks = "use std.macros.{Code, Module, Tokens}\n\npub macro brought(input: Tokens) -> Code {\n    var all: String = \"\"\n    for u in Module.here().uses() { all.push_str(\"{u.name}={u.module.name}/{u.item:?}/{u.is_pub} \") }\n    Code.str(all)\n}\n";
    let other = "pub fn is_long(n: u32) -> bool { n > {by} }\n\npub fn is_short(n: u32) -> bool { n < 9 }\n";
    let main = "use asks.brought\n{uses}\n\nfn far(n: u32) -> u32 { n +% {by} }\n\nfn main()\n    needs Out\n{\n    Out.println(\"{brought! {}} {is_long(7)} {far(3)}\")\n}\n";
    let steps = [
        ("use other.is_long", 1, false),
        ("use other.is_long", 2, true),
        ("use other.is_long\n\n", 2, true),
        ("use other.is_long\nuse other.is_short", 2, false),
        ("use other.is_short\nuse other.is_long", 3, true),
        ("use other.{is_long, is_short as short}", 3, false),
        ("use other.{is_long}\npub use other.is_short as short", 3, false),
        ("use other.{is_long}\npub use other.is_short as short\n\nfn beside() -> u32 { 4 }", 4, true),
        ("use other.is_long", 4, false),
    ];
    let root = fresh("edits-of-uses");
    for how in MODES {
        let dir = root.join(how.join("-"));
        std::fs::create_dir_all(&dir).unwrap();
        for (i, (uses, by, stays)) in steps.into_iter().enumerate() {
            let filled = |text: &str| text.replace("{uses}", uses).replace("{by}", &by.to_string());
            save(&dir, &vec![("main.dream".into(), filled(main)), ("asks.dream".into(), asks.to_owned()), ("other.dream".into(), filled(other))]);
            let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build_with(always_with_a_new_state(&dir), &dir, how, "--cache=store", "program"));
            assert!(clean.code == Some(0), "{}", clean.describe());
            assert!(reused == clean, "{how:?}, step {i}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            assert!(reused.quick || !stays, "{how:?}, step {i} was built anew");
            wait_for_new_states(&dir);
        }
    }
    remove(&root);
}

#[test]
fn callbacks_that_come_and_go_are_told_apart_as_in_a_clean_build() {
    let dir = fresh("edits-told-apart");
    let text = "type Act = move fn(u64) -> u64\n\n{const}@noinline\nfn act(kind: u64, n: u64) -> Act\n    needs Alloc\n{\n    let name = \"the name of {n} is long\"\n    let list = [n, n + 1]\n{arms}    move |x| x + 9\n}\n\nfn main()\n    needs Out, Alloc\n{\n    var sum = 0u64\n    for turn in 0..40u64 {\n        var all: Vec<Act> = (0..12u64).map(|i| act(i, turn)).collect()\n        all.remove(turn as usize % 12)\n        for f in all { sum = sum * 7 % 1_000_003 + f(sum % 100) }\n    }\n    Out.println(\"{{first}}\")\n}\n";
    let arm = |i: usize| {
        let body = ["x + n", "x + name.len as u64", "{ let _ = list.len; x }", "{ let _ = name.len; x }", "x ^ n"].get(i).map_or_else(|| format!("x * {i} + name.len as u64"), |b| b.to_string());
        format!("    if kind == {i} {{ return move |x| {body} }}\n")
    };
    let main = |kinds: usize, by_name: bool| {
        let (first, named) = if by_name { ("FIRST(sum)", "const FIRST: Act = move |x| x + 3\n\n") } else { ("sum", "") };
        text.replace("{arms}", &(0..kinds).map(arm).collect::<String>()).replace("{first}", first).replace("{const}", named)
    };
    let steps = [(2, false), (3, false), (2, false), (5, false), (5, true), (5, false), (11, false), (6, false), (6, true), (1, true), (4, true), (4, false)];
    for how in &MODES[..3] {
        for (i, (kinds, by_name)) in steps.iter().enumerate() {
            save(&dir, &vec![("main.dream".into(), main(*kinds, *by_name))]);
            let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, "--cache=store", "program"));
            assert!(clean.code == Some(0), "{}", clean.describe());
            assert!(reused == clean, "{how:?}, step {i}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            wait_for_new_states(&dir);
        }
    }
    remove(&dir);
}

#[test]
fn what_a_macro_makes_twice_is_told_at_the_second_place_wherever_its_item_was() {
    let kept = "macro kept(args: Tokens, item: Item) -> Item {\n    let table = Code.ident(\"Of{item.name}\")\n    item.beside(quote {\n        struct $table {}\n        impl Named for $table { fn name(self) -> u32 { 1 } }\n    })\n}";
    let first = "@kept\nfn first(n: u32) -> u32 { n }";
    let (other, main) = ("struct Other { a: u32 }", "fn main() needs Out { Out.println(\"{first(1)} {Offirst {}.name()}\") }");
    let text = |items: &[&str]| format!("use std.macros.{{Code, Item, Tokens}}\n\ntrait Named {{ fn name(self) -> u32 }}\n\n{}\n", items.join("\n\n"));
    let orders = [vec![kept, first, main], vec![main, first, first, kept], vec![first, kept, first, main], vec![main, first, other, first, kept], vec![first, main, kept, first], vec![other, first, first, main, kept]];
    let dir = fresh("edits-made-twice");
    let save = |items: &[&str]| save(&dir, &vec![("main.dream".into(), text(items))]);
    for before in [vec![kept, first, main], vec![main, kept, first], vec![kept, main, other, first]] {
        for (i, after) in orders.iter().enumerate() {
            save(&before);
            wait_for_new_states(&dir);
            build_with(always_with_a_new_state(&dir), &dir, MODES[0], "--cache=store", "program");
            wait_for_new_states(&dir);
            save(after);
            let (clean, reused) = (build(&dir, MODES[0], "--no-cache", "clean"), build(&dir, MODES[0], "--cache=store", "program"));
            assert!(reused == clean, "order {i}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            assert_eq!(clean.diagnostics.contains("E0232"), i > 0, "{}", clean.describe());
        }
    }
    remove(&dir);
}

#[test]
fn a_function_that_gave_closures_away_is_replaced() {
    let dir = fresh("edits-given-away");
    let text = "struct Pair {\n    left: String\n    n: u32\n}\n\nfn long(p: Pair) -> bool { p.left.len + p.n as usize > 2 }\n\nfn main()\n    needs Alloc, Out\n{\n    let limit = \"a\".to_string()\n    var tests: Vec<move fn(Pair) -> bool> = [move |p| long(p)]\n    tests.push(move |p| p.left == limit)\n    for t in tests { Out.println(\"{t(Pair { left: \"abc\".to_string(), n: 1 })}\") }\n}\n";
    let steps = [text.to_owned(), text.replace("needs Alloc, Out", "needs Out, Alloc"), text.replace("move |p| long(p)", "move |p| !long(p)"), text.replace("fn main()", "fn long2() {}\n\nfn main()"), text.to_owned()];
    for how in MODES {
        for (i, text) in steps.iter().enumerate() {
            save(&dir, &vec![("main.dream".into(), text.clone())]);
            let clean = build(&dir, how, "--no-cache", "clean");
            let mut compiler = command(&COMPILER, &dir, &[]);
            compiler.env("DREAM_SHOW_EVERY_CRASH", "1").env("DREAM_COMPARES_ANSWERS", "1");
            let reused = build_with(compiler, &dir, how, "--cache=store", "program");
            assert!(reused == clean && clean.code == Some(0), "{how:?}, step {i}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            wait_for_new_states(&dir);
        }
    }
    remove(&dir);
}

#[test]
fn a_main_that_names_what_is_edited_is_built_as_in_a_clean_build() {
    let dir = fresh("edits-main");
    let text = "pub enum Trouble {\n    Refused\n    Late { by: u32 }\n}\n\nimpl Display for Trouble {\n    fn fmt(self, mut out: Fmt) { out.write(\"trouble\") }\n}\n\nfn work(n: u32) -> u32\n    fails Trouble\n{\n    if n > 40 { fail Trouble.Late { by: n } }\n    n +% 1\n}\n\nfn other(n: u32) -> u32 { n *% 3 }\n\n@noinline\nfn main()\n    needs Out\n    fails Trouble\n{\n    let n = work(7)?\n    Out.println(\"{other(n)}\")\n    let m = work(n +% 40)?\n    Out.println(\"{m}\")\n}\n";
    let more = text.replace("    Refused\n", "    Refused\n    Huge { a: u64, b: u64, c: u64 }\n");
    let allocates = text.replace("    needs Out\n", "    needs Out, Alloc\n").replace("{other(n)}", "{[n, 2].to_vec().len}");
    let steps = [
        text.to_owned(),
        more.clone(),
        text.replace("Late { by: u32 }", "Late { by: u64 }").replace("by: n }", "by: n as u64 }"),
        text.replace("    fails Trouble\n{\n    let n", "{\n    let n").replace(")?\n", ") else { return }\n"),
        more.replace("n *% 3", "n *% 5"),
        allocates.clone(),
        allocates.replace("    Refused\n", ""),
        text.replace("Trouble", "Worry"),
        text.replace("@noinline\n", ""),
        text.replace("fn main()", "fn start()"),
        text.to_owned(),
    ];
    let small: &[&str] = &["build", "--small", "--target=x86_64-linux"];
    for how in ITEM_MODES.iter().chain([&small]) {
        for (i, text) in steps.iter().enumerate() {
            save(&dir, &vec![("main.dream".into(), text.clone())]);
            let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, "--cache=store", "program"));
            assert!(reused == clean, "{how:?}, step {i}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            assert!(clean.code == Some(0) || i == 9, "{how:?}, step {i}\n{}", clean.describe());
            assert!(i != 1 || reused.quick, "{how:?}\n{}", reused.describe());
            wait_for_new_states(&dir);
        }
    }
    remove(&dir);
}

#[test]
fn a_name_that_other_modules_have_too_is_looked_for_only_where_it_can_be_meant() {
    let of_modules = |sources: Sources, name: &str| {
        let dir = fresh(name);
        save(&dir, &sources);
        let check = || {
            let out = command(&COMPILER, &dir, &["check", "--time", "main.dream"]).output().unwrap();
            let said = String::from_utf8(out.stderr).unwrap();
            assert!(out.status.success(), "{said}");
            said.lines().filter(|l| l.starts_with("check ")).filter_map(|l| l.split(" bodies").next()?.split_whitespace().last()?.parse::<usize>().ok()).sum::<usize>()
        };
        let all = check();
        wait_for_new_states(&dir);
        let edited: Sources = sources.iter().map(|(file, text)| {
            let text = if file.ends_with("users.dream") { text.replace("most(area: u32, more: u32)", "most(area: u32, more: u32, grow: u32)") } else { text.replace("most(1, 2)", "most(1, 2, 3)") };
            (file.clone(), text)
        }).collect();
        assert_eq!(edited.iter().zip(&sources).filter(|(a, b)| a != b).count(), 2);
        save(&dir, &edited);
        let again = check();
        remove(&dir);
        assert!(all > 15 && again == 2, "{name}: {all} bodies at first, {again} after the edit");
    };
    of_modules(modules_with_the_same_names(true), "names-looked-for");
    of_modules(packages_with_the_same_names(), "names-looked-for-in-packages");
}

#[test]
fn builds_after_edits_of_what_modules_import_equal_clean_builds() {
    campaign("edits-imports", 24, 16, &ITEM_MODES, edit_imports, |i| modules_with_the_same_names(i % 3 == 0));
    let in_modules = |r: &mut Rng, sources: &mut Sources| {
        let (mut modules, others): (Sources, Sources) = std::mem::take(sources).into_iter().partition(|s| s.0.ends_with(".dream"));
        edit_imports(r, &mut modules);
        modules.extend(others);
        *sources = modules;
    };
    campaign("edits-imports-packages", 16, 12, &ITEM_MODES, in_modules, |_| packages_with_the_same_names());
}

#[test]
fn a_folder_that_appears_beside_a_module_is_noticed() {
    let one = "pub fn two() -> u32 { 2 }\npub fn three() -> u32 { 3 }\n";
    let main = "use one.{two, three}\n\nfn main()\n    needs Out\n{\n    Out.println(\"{two()} {three()}\")\n}\n";
    let before: Sources = vec![("main.dream".into(), main.into()), ("one.dream".into(), one.into())];
    let more = |file: &str, text: &str| before.iter().cloned().chain([(file.to_owned(), text.to_owned())]).collect::<Sources>();
    let dir = fresh("edits-folder-appears");
    for (i, after) in [more("one/two.dream", "pub fn four() -> u32 { 4 }\n"), more("one/three.dream", "pub fn wrong() -> u32 { \"\" }\n"), more("one.proof.dream", "law small {\n    any n: u32\n    n > 7\n}\n"), more("main/two.dream", "")].into_iter().enumerate() {
        for how in MODES {
            for (step, sources) in [&before, &before, &after, &after, &before].into_iter().enumerate() {
                save(&dir, sources);
                for folder in ["one", "main"].map(|f| dir.join(f)).iter().filter(|_| sources.len() == before.len()) {
                    let _ = std::fs::remove_dir_all(folder);
                }
                let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, "--cache=store", "program"));
                assert!(reused == clean, "{i}, {how:?}, step {step}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
                wait_for_new_states(&dir);
            }
        }
    }
    remove(&dir);
}

#[test]
fn a_name_that_changes_leaves_the_others_of_its_import_alone() {
    const MODULES: usize = 12;
    let shapes = "pub struct Shape { pub w: u32, pub h: u32 }\n\npub fn area(s: Shape) -> u32 { s.w *% s.h }\n\npub fn mix(a: u32) -> u32 { a ^ 7 }\n\npub fn unused(a: u32) -> u32 { a / 3 }\n";
    let module = |i: usize| {
        let before = if i == 0 { String::new() } else { format!("use part{}.{{Holder{}, held{}}}\n", i - 1, i - 1, i - 1) };
        let inner = if i == 0 { String::new() } else { format!(", pub inner: Holder{}", i - 1) };
        let made = if i == 0 { String::new() } else { format!(", inner: held{}(n)", i - 1) };
        format!("use shapes.{{Shape, area, mix}}\n{before}\npub struct Holder{i} {{ pub shape: Shape{inner} }}\n\npub fn held{i}(n: u32) -> Holder{i} {{ Holder{i} {{ shape: Shape {{ w: n, h: {i} }}{made} }} }}\n\npub fn sum{i}(h: Holder{i}) -> u32 {{ area(h.shape) +% {i} }}\n\npub fn mixed{i}(n: u32) -> u32 {{ {} }}\n", if i % 4 == 0 { "mix(n)" } else { "n / 2" })
    };
    let main = format!("{}\nfn main()\n    needs Out\n{{\n{}}}\n", (0..MODULES).map(|i| format!("use part{i}.{{held{i}, sum{i}, mixed{i}}}\n")).collect::<String>(), (0..MODULES).map(|i| format!("    Out.println(\"{{sum{i}(held{i}(2))}} {{mixed{i}(3)}}\")\n")).collect::<String>());
    let whole: Sources = [("main.dream".to_owned(), main), ("shapes.dream".to_owned(), shapes.to_owned())].into_iter().chain((0..MODULES).map(|i| (format!("part{i}.dream"), module(i)))).collect();
    let with = |from: &str, to: &str| -> Sources { whole.iter().map(|(file, text)| (file.clone(), text.replace(from, to))).collect() };
    let edits = [
        ("a parameter more", with("fn mix(a: u32)", "fn mix(a: u32, b: u32)").into_iter().map(|(file, text)| (file, text.replace("a ^ 7", "a ^ b").replace("mix(n)", "mix(n, 3)"))).collect(), 1 + MODULES / 4),
        ("a name more in one list", with("mix}\nuse part4.{Holder4,", "mix, unused}\nuse part4.{Holder4,").into_iter().map(|(file, text)| (file, text.replace("fn mixed5(n: u32) -> u32 { n / 2 }", "fn mixed5(n: u32) -> u32 { unused(n) }"))).collect(), 1),
        ("a name less in one list", with("{Shape, area, mix}\nuse part4.{Holder4,", "{Shape, area}\nuse part4.{Holder4,"), 1),
        ("a list in another order", with("{Shape, area, mix}", "{mix, area, Shape}"), 0),
    ];
    let check = |dir: &Path, sources: &Sources| {
        save(dir, sources);
        let out = command(&COMPILER, dir, &["check", "--time", "main.dream"]).output().unwrap();
        let said = String::from_utf8(out.stderr).unwrap();
        assert!(out.status.success(), "{said}");
        wait_for_new_states(dir);
        said.lines().filter(|l| l.starts_with("check ")).filter_map(|l| l.split(" bodies").next()?.split_whitespace().last()?.parse::<usize>().ok()).sum::<usize>()
    };
    let edits: Vec<(&str, Sources, usize)> = edits.into();
    for (what, edited, most) in &edits {
        assert!(*edited != whole, "{what}");
        let dir = fresh("edits-one-name-of-an-import");
        let all = check(&dir, &whole);
        let again = check(&dir, edited);
        assert!(all > 3 * MODULES && again <= *most, "{what}: {all} bodies at first, {again} after the edit");
        for how in MODES {
            save(&dir, &whole);
            build(&dir, how, "--cache=store", "program");
            wait_for_new_states(&dir);
            save(&dir, edited);
            let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, "--cache=store", "program"));
            assert!(reused == clean, "{what}, {how:?}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            wait_for_new_states(&dir);
        }
        remove(&dir);
    }
}

#[test]
fn an_edit_of_one_item_with_an_attribute_macro_leaves_the_others_alone() {
    let kernels = |step: &str| -> String {
        let each = |i: usize| format!("@shader.kernel(64)\npub fn moved{i}(mut star: Star, step: f32) {{\n    star.place += star.speed * step\n    star.age += step * {}\n}}\n\n", if i == 3 { step.to_owned() } else { format!("{i}.25") });
        format!("use std.shader\nuse std.shader.At\n\npub struct Star {{ place: [f32; 3], age: f32, speed: [f32; 3], seed: u32 }}\n\n{}", (0..8).map(each).collect::<String>())
    };
    let shown: String = (0..8).map(|i| format!("    Out.println(\"{{stars.moved{i}.code().code.len}}\")\n")).collect();
    let main = format!("use stars\n\nfn main()\n    needs Out\n{{\n{shown}}}\n");
    for (name, more) in [("made-at-the-end", ""), ("made-and-lines", "\n\n"), ("made-and-a-word", "// the end"), ("made-before-another", "pub fn last() -> u32 { 1 }\n")] {
        let dir = fresh(name);
        let write = |step: &str| save(&dir, &vec![("main.dream".into(), main.clone()), ("stars.dream".into(), kernels(step).trim_end().to_owned() + more)]);
        let check = || {
            let out = command(&COMPILER, &dir, &["check", "--time", "main.dream"]).output().unwrap();
            let said = String::from_utf8(out.stderr).unwrap();
            assert!(out.status.success(), "{said}");
            said.lines().filter(|l| l.starts_with("check ")).filter_map(|l| l.split(" bodies").next()?.split_whitespace().last()?.parse::<usize>().ok()).sum::<usize>()
        };
        write("3.25");
        let all = check();
        wait_for_new_states(&dir);
        write("7.75");
        let again = check();
        assert!(all > 15 && again <= 2, "{name}: {all} bodies at first, {again} after the edit");
        let (clean, reused) = (build(&dir, ITEM_MODES[0], "--no-cache", "clean"), build(&dir, ITEM_MODES[0], "--cache=store", "program"));
        assert!(reused == clean, "{name}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
        remove(&dir);
    }
}

#[test]
fn builds_after_edits_of_the_corpus_equal_clean_builds() {
    let corpus = corpus_files();
    campaign("edits-corpus", corpus.len(), 8, &MODES, in_a_file(edit), |i| alone(&corpus[i % corpus.len()]));
}

#[test]
fn builds_after_edits_of_some_of_the_corpus_equal_clean_builds() {
    let small: Vec<Sources> = corpus_files().iter().map(|p| alone(p)).filter(|s| s[0].1.len() < 4 << 10).collect();
    campaign("edits-some", 60, 8, &MODES, in_a_file(edit), |i| small[i * 23 % small.len()].clone());
}

#[test]
fn several_faults_repaired_one_after_another_are_told_as_in_clean_builds() {
    let corpus = corpus_files();
    campaign_that_goes_on(92, "edits-faults", 40, 14, &FAULT_MODES, break_or_repair, |i| with_faults(i, alone(&corpus[i % corpus.len()])));
    campaign_that_goes_on(92, "edits-faults-dense", 80, 12, &FAULT_MODES, break_or_repair, |i| with_faults(i, vec![("main.dream".into(), RESTS_ON_OTHERS.into())]));
    campaign_that_goes_on(92, "edits-faults-modules", 12, 12, &FAULT_MODES, break_or_repair, |i| with_faults(i, if i % 2 == 0 { several_modules() } else { by_name(&corpus, i) }));
}

#[test]
fn builds_after_edits_of_programs_that_give_memory_back_equal_clean_builds() {
    let corpus: Vec<Sources> = corpus_files().iter().map(|p| alone(p)).filter(|s| s[0].1.contains("Alloc = Heap {}")).collect();
    assert!(corpus.len() > 20);
    campaign("edits-heap", 40, 12, &ITEM_MODES, in_a_file(edit_body), |i| corpus[i % corpus.len()].clone());
    campaign("edits-heap-items", 20, 12, &ITEM_MODES, edit_items, |i| corpus[i % corpus.len()].clone());
}

#[test]
fn builds_after_edits_of_what_macros_write_equal_clean_builds() {
    let corpus: Vec<Sources> = corpus_files().iter().map(|p| alone(p)).filter(|s| ["macro ", "\n@shader.", "use actor"].iter().any(|w| s[0].1.contains(w))).collect();
    assert!(corpus.len() > 20);
    campaign("edits-macros", 40, 12, &ITEM_MODES, in_a_file(edit_body), |i| corpus[i % corpus.len()].clone());
    campaign("edits-macros-items", 20, 12, &ITEM_MODES, edit_items, |i| corpus[i % corpus.len()].clone());
}

const ABOUT_ITEMS: &str = "macro names(input: Tokens) -> Code {\n    var all: String = \"\"\n    for i in Module.here().items() { all.push_str(\"{i.name}/{i.fields.len} \") }\n    Code.str(all)\n}\n\nmacro small(input: Tokens) -> Code {\n    var all: String = \"\"\n    for i in Module.here().marked(\"inline\") { all.push_str(\"{i.name} \") }\n    Code.str(all)\n}\n\nmacro beside(input: Tokens) -> Code {\n    var all: String = \"\"\n    for i in Module.named(\"side\").unwrap().items() { all.push_str(\"{i.name} \") }\n    Code.str(all)\n}\n\npub macro nothing(input: Tokens) -> Code {\n    quote {}\n}\n\npub macro kept(args: Tokens, item: Item) -> Item {\n    let table = Code.ident(\"Of{item.name}\")\n    let name = Code.ident(item.name)\n    item.beside(quote {\n        struct $table {}\n        impl $table {\n            fn answer() -> u64 { $name(3) }\n        }\n    })\n}\n\npub macro gone(args: Tokens, item: Item) -> Item {\n    item.beside(quote {})\n}\n";

const LISTED: [&str; 10] = [
    "struct Kind# { a: u32, b#: u32 }",
    "@inline\nfn light#(n: u32) -> u32 { n +% # }",
    "@kept\nfn stays#(n: u64) -> u64 {\n    n +% #\n}",
    "@shader.kernel(64)\nfn moved#(mut here: f32, step: f32) {\n    here += step * #.25\n}",
    "@derive(Eq)\nstruct Same# { a: u32 }",
    "@gone\nfn plain#(n: u32) -> u32 { n *% # }",
    "nothing! { # }",
    "const LIMIT#: u32 = #",
    "enum Turn# { Left, Right }",
    "@kept\n@inline\nfn both#(n: u64) -> u64 { n ^ # }",
];

fn listed(kind: usize, number: usize) -> String {
    LISTED[kind].replace('#', &number.to_string())
}

fn a_program_that_lists_its_items(seed: usize) -> Sources {
    let mut r = Rng::new(seed as u64 ^ 0x11575);
    let some = |r: &mut Rng, most: usize| (0..r.range(2, most)).map(|_| r.below(LISTED.len())).zip(1..).collect::<Vec<(usize, usize)>>();
    let (own, others) = (some(&mut r, 12), some(&mut r, 6));
    let mut shown = String::new();
    for (kind, k) in own.iter().filter(|_| r.chance(70)) {
        shown += &match kind {
            1 => format!("    Out.println(\"{{light{k}(4)}}\")\n"),
            2 => format!("    Out.println(\"{{Ofstays{k}.answer()}}\")\n"),
            3 => format!("    Out.println(\"{{moved{k}.code().code.len}}\")\n"),
            4 => format!("    Out.println(\"{{Same{k} {{ a: 1 }} == Same{k} {{ a: 1 }}}}\")\n"),
            9 => format!("    Out.println(\"{{Ofboth{k}.answer()}}\")\n"),
            _ => continue,
        };
    }
    let main = format!("fn main() needs Out {{\n    Out.println(names! {{}})\n    Out.println(small! {{}})\n    Out.println(beside! {{}})\n    nothing! {{}}\n{shown}}}");
    let mut all: Vec<String> = own.iter().map(|(kind, k)| listed(*kind, *k)).collect();
    all.insert(r.below(all.len() + 1), ABOUT_ITEMS.trim_end().to_owned());
    all.insert(r.below(all.len() + 1), main);
    let side: Vec<String> = others.iter().map(|(kind, k)| listed(*kind, *k)).collect();
    let imports = "use std.macros.{Code, Item, Module, Tokens}\nuse std.shader\n\n";
    vec![("main.dream".into(), format!("{imports}use side\n\n{}\n", all.join("\n\n"))), ("side.dream".into(), format!("use main.{{gone, kept, nothing}}\n{imports}{}\n", side.join("\n\n")))]
}

const NOTES: &str = "notes.txt";
const READS_BODIES: &str = "body bodies";
const ASKS: &str = "use std.macros.{Code, Item, MacroError, Module, Tokens, Type}\nuse std.package.Package\n\ncomptime fn shown(t: Type, deep: usize) -> String {\n    var s: String = \"{t.module}.{t.text}\"\n    if deep > 0 {\n        for f in t.fields { s.push_str(\"({f.name}: {shown(f.ty, deep - 1)})\") }\n        for v in t.variants { s.push_str(\"|{v.name}\") }\n        for a in t.attrs { s.push_str(\"@{a.name}\") }\n    }\n    s\n}\n\ncomptime fn about(i: Item, asked: Tokens) -> String {\n    var s: String = \"{i.name}\"\n    for w in asked {\n        if w.is(\"params\") { s.push_str(\" {i.params.len}\") }\n        if w.is(\"names\") { for p in i.params { s.push_str(\" {p.name}\") } }\n        if w.is(\"types\") {\n            for p in i.params { if p.ty is Some(t) { s.push_str(\" {shown(t, 2)}\") } }\n            if i.result is Some(t) { s.push_str(\" -> {shown(t, 1)}\") }\n        }\n        if w.is(\"body\") { if i.body is Some(b) { s.push_str(\" {b}\") } }\n        if w.is(\"long\") { if i.body is Some(b) { if \"{b}\".len > 24 { s.push_str(\" long\") } } }\n        if w.is(\"fields\") { for f in i.fields { s.push_str(\" {f.index} {f.name}: {shown(f.ty, 1)}\") } }\n        if w.is(\"variants\") { for v in i.variants { s.push_str(\" {v.name}/{v.fields.len}\") } }\n        if w.is(\"attrs\") { for a in i.attrs { s.push_str(\" @{a.name}({a.args.raw()})\") } }\n        if w.is(\"generics\") { for g in i.generics { s.push_str(\" <{g}>\") } }\n        if w.is(\"services\") { for t in i.services { s.push_str(\" needs {t.text}\") } }\n        if w.is(\"contracts\") { for c in i.preconditions { s.push_str(\" requires {c}\") } }\n        if w.is(\"open\") { if i.is_pub { s.push_str(\" pub\") } }\n        if w.is(\"of\") { if i.of is Some(t) { s.push_str(\" of {t.text}\") } }\n        if w.is(\"inside\") { for m in i.items { s.push_str(\" [{m.name} {m.params.len}]\") } }\n        if w.is(\"bodies\") { for m in i.items { if m.body is Some(b) { s.push_str(\" [{m.name} {b}]\") } } }\n    }\n    s\n}\n\ncomptime fn all(items: [Item], asked: Tokens) -> String {\n    var s: String = \"\"\n    for i in items { s.push_str(\"{about(i, asked)}; \") }\n    s\n}\n\npub macro told(input: Tokens) -> Code { Code.str(all(Module.here().items(), input)) }\n\npub macro told_beside(input: Tokens) -> Code { Code.str(all(Module.named(\"side\").unwrap().items(), input)) }\n\npub macro marked(input: Tokens) -> Code { Code.str(all(Module.here().marked(\"inline\"), input)) }\n\npub macro sized(input: Tokens) -> Code { Code.int((all(Module.here().items(), input).len % 2) as i64) }\n\npub macro read(input: Tokens) -> Code { Code.str(Package.text(\"notes.txt\")) }\n\npub macro words(input: Tokens) -> Code {\n    var s: String = all(Module.here().items(), input)\n    for t in Package.tokens(\"notes.txt\") { s.push_str(\"<{t.text}>\") }\n    Code.str(s)\n}\n\npub macro filed(args: Tokens, item: Item) -> Item {\n    let name = Code.ident(\"FILED_{item.name}\")\n    let text = Code.str(\"{about(item, args)} {Package.text(\"notes.txt\").len}\")\n    item.beside(quote { const $name: str = $text })\n}\n\npub macro wraps(input: Tokens) -> Code { quote { told! { $input } } }\n\npub macro noted(args: Tokens, item: Item) -> Item {\n    let name = Code.ident(\"NOTED_{item.name}\")\n    let text = Code.str(about(item, args))\n    item.beside(quote { const $name: str = $text })\n}\n\npub macro hidden(args: Tokens, item: Item) -> Item {\n    let n = all(Module.here().items(), args).len\n    if n > 100000 { item.beside(quote { fn never() {} }) } else { item }\n}\n\npub macro counted(args: Tokens, item: Item) -> Item {\n    var n = 0\n    for i in Module.here().items() { n += i.params.len }\n    let text = Code.str(about(item, args))\n    item.add_item(quote {\n        pub fn many(self) -> usize { $(Code.int(n as i64)) }\n    }).add_item(quote {\n        pub fn about(self) -> str { $text }\n    })\n}\n\npub trait Small {\n    fn own(self) -> u32\n    fn size(self) -> u32 { self.own() +% 8 }\n}\n\npub trait Large {\n    fn own(self) -> u32\n    fn size(self) -> u32 { self.own() +% 64 }\n}\n\npub macro stands(args: Tokens, item: Item) -> Item {\n    let name = Code.ident(item.name)\n    item.beside(quote { impl $args for $name { fn own(self) -> u32 { self.a } } })\n}\n\npub macro listed(args: Tokens, item: Item) -> Item {\n    let name = Code.ident(\"listed_{item.name}\")\n    item.beside(quote { fn $name() -> str { told! { $args } } })\n}\n\npub macro seeing(args: Tokens, item: Item) -> Item {\n    item.add_item(quote {\n        pub fn seen(self) -> str { told! { $args } }\n    }).add_item(quote {\n        pub fn name(self) -> str { \"seen\" }\n    })\n}\n\npub macro kept(args: Tokens, item: Item) -> Item { item }\n\npub macro hand(input: Tokens) -> Code { input.code() }\n\npub macro calls(args: Tokens, item: Item) -> Item\n    fails MacroError\n{\n    let name = Code.ident(args[0].text)\n    var all = Code.empty()\n    for m in item.items { all = all + quote { $m } }\n    Item.of(quote { impl $name { pub fn nothing(self) -> u32 { 0 } } })?.beside(quote { hand! { impl $name { $all } } })\n}\n\npub macro besides(args: Tokens, item: Item) -> Item {\n    let name = args[0].text\n    let (count, beside) = (Code.ident(\"count_{name}\"), Code.ident(\"Beside{name}\"))\n    let n = Module.here().items().len\n    item.beside(quote { pub fn $count() -> usize { $(Code.int(n as i64)) } pub struct $beside { x: u32 } })\n}\n\npub macro again(args: Tokens, item: Item) -> Item {\n    let name = Code.ident(\"more_{item.name}\")\n    item.beside(quote { @noted($args) fn $name(n: u32) -> u32 { n } })\n}\n\npub macro grows(args: Tokens, item: Item) -> Item {\n    var n = 0\n    if item.body is Some(b) { n = \"{b}\".len }\n    let (name, made) = (Code.ident(\"grown_{item.name}\"), Code.ident(\"Grown_{item.name}\"))\n    let more = if n % 2 == 0 { quote { , more: u32 = 5 } } else { Code.empty() }\n    item.beside(quote {\n        @inline fn $name(a: u32 $more) -> u32 { a +% $(Code.int(n as i64)) }\n        struct $made { a: u32 $more }\n        impl $made { fn long(self) -> u32 { self.a +% $(Code.int(n as i64)) } }\n    })\n}\n\npub macro late(args: Tokens, item: Item) -> Item {\n    let (name, about) = (Code.ident(\"late_{item.name}\"), Code.ident(args[0].text))\n    item.beside(quote { @noted(types) fn $name(n: u32, s: $about) -> u32 { n ^ s.a } })\n}\n";

const ASKED_ABOUT: [&str; 27] = [
    "pub struct Kind# { a: u32, b#: u32 }",
    "enum Turn# { Left, Right(u32) }",
    "pub fn plain#(n: u32) -> u32 { n +% # }",
    "@inline\nfn light#(n: u32, by: u32) -> u32 { n +% by *% # }",
    "@noted(names body)\nfn known#(n: u32) -> u32 {\n    n ^ #\n}",
    "@noted(types long)\nfn typed#(n: u32, s: Pair) -> u32 {\n    n ^ s.a\n}",
    "struct Own# { a: u32 }\n@counted(inside)\nimpl Own# {\n    pub fn get(self) -> u32 { self.a +% # }\n    pub fn text(self) -> str { \"own #\" }\n}",
    "struct Read# { a: u32 }\n@counted(bodies of)\nimpl Read# {\n    pub fn get(self) -> u32 { self.a +% # }\n    pub fn text(self) -> str { \"read #\" }\n}",
    "struct Asks# { a: u32 }\nimpl Asks# {\n    pub fn get(self) -> u32 { self.a +% # }\n    pub fn text(self) -> str { told! { params } }\n}",
    "@hidden(params)\nfn seen#(n: u32) -> u32 {\n    n +% #\n}",
    "@hidden(body bodies)\nfn looked#(n: u32) -> u32 {\n    n *% #\n}",
    "@noted(fields attrs)\nstruct Noted# { a: u32, b: Pair }",
    "@derive(Eq)\nstruct Same# { a: u32 }",
    "fn told#() -> str { wraps! { variants open } }",
    "fn limit#(n: u32) -> u32\n    requires n < 1#\n{\n    n +% 1\n}",
    "const LIMIT#: u32 = #",
    "@hidden(contracts services)\n@noted(contracts)\nfn both#(n: u32) -> u32\n    requires n < 1#\n{\n    n ^ 1\n}",
    "@filed(names)\nfn from#(n: u32) -> u32 {\n    n ^ #\n}",
    "struct Bare# { a: u32 }\nimpl Bare# {\n    pub fn get(self) -> u32 { self.a +% # }\n    pub fn text(self) -> str { \"bare #\" }\n}",
    "@stands(Small)\npub struct Stood# { a: u32 }",
    "@listed(names)\nstruct Listed# { a: u32 }",
    "struct Sees# { a: u32 }\n@seeing(params)\nimpl Sees# {\n    pub fn get(self) -> u32 { self.a +% # }\n}",
    "struct Marks# { a: u32 }\n@kept\nimpl Marks# {\n    @kept\n    pub fn get(self) -> u32 { self.a +% # }\n    pub fn text(self) -> str { \"marks #\" }\n}",
    "struct Calls# { a: u32 }\n@calls(Calls#)\nimpl Calls# {\n    pub fn get(self) -> u32 { self.a +% # }\n    pub fn text(self) -> str { \"calls #\" }\n}",
    "struct Count# { a: u32 }\n@besides(Count#)\nimpl Count# {\n    pub fn get(self) -> u32 { self.a +% # }\n    pub fn text(self) -> str { \"count #\" }\n}",
    "@again(names)\nfn first#(n: u32) -> u32 { n +% # }",
    "@grows\nfn grow#(n: u32) -> u32 {\n    n ^ #\n}\n@late(Grown_grow#)\nfn after#(n: u32) -> u32 { n +% # }",
];

const SHOWS: [&str; 27] = [
    "",
    "",
    "plain#(4)",
    "light#(4, 5)",
    "known#(4)|NOTED_known#",
    "typed#(4, Pair { a: 1, b: 2 })|NOTED_typed#",
    "Own# { a: 1 }.get()|Own# { a: 1 }.text()|Own# { a: 1 }.many()|Own# { a: 1 }.about()",
    "Read# { a: 1 }.get()|Read# { a: 1 }.text()|Read# { a: 1 }.about()",
    "Asks# { a: 1 }.get()|Asks# { a: 1 }.text()",
    "seen#(3)",
    "looked#(3)",
    "NOTED_Noted#",
    "Same# { a: 1 } == Same# { a: 1 }",
    "told#()",
    "limit#(1)",
    "LIMIT#",
    "both#(2)|NOTED_both#",
    "from#(2)|FILED_from#",
    "Bare# { a: 1 }.get()|Bare# { a: 1 }.text()",
    "Stood# { a: 1 }.size()",
    "listed_Listed#()",
    "Sees# { a: 1 }.get()|Sees# { a: 1 }.seen()|Sees# { a: 1 }.name()",
    "Marks# { a: 1 }.get()|Marks# { a: 1 }.text()",
    "Calls# { a: 1 }.get()|Calls# { a: 1 }.text()|Calls# { a: 1 }.nothing()",
    "Count# { a: 1 }.get()|Count# { a: 1 }.text()|count_Count#()|BesideCount# { x: 1 }.x",
    "first#(1)|more_first#(1)|NOTED_more_first#",
    "grow#(1)|grown_grow#(2)|Grown_grow# { a: 3 }.long()|late_after#(1, Grown_grow# { a: 4 })|NOTED_late_after#",
];

fn a_program_whose_macros_ask(seed: usize) -> Sources {
    let mut r = Rng::new(seed as u64 ^ 0xa5ced);
    let some = |r: &mut Rng, most: usize| (0..r.range(2, most)).map(|_| r.below(ASKED_ABOUT.len())).zip(1..).collect::<Vec<(usize, usize)>>();
    let (own, others) = (some(&mut r, 12), some(&mut r, 6));
    let shown: String = own.iter().filter(|_| r.chance(80)).map(|(kind, k)| SHOWS[*kind].split('|').filter(|s| !s.is_empty()).map(|s| format!("    Out.println(\"{{{}}}\")\n", s.replace('#', &k.to_string()))).collect::<String>()).collect();
    let words = ["params", "names", "types", "body", "long", "fields", "variants", "attrs", "generics", "services", "contracts", "open", "of", "inside", "bodies"];
    let reads_bodies = seed % 4 == 1;
    let asked = |r: &mut Rng| if reads_bodies { READS_BODIES.to_owned() } else { format!("{} {}", r.pick(&words), r.pick(&words)) };
    let often = if reads_bodies || seed % 3 == 0 { 50 } else { 12 };
    let asks = |r: &mut Rng, macro_: &str| if r.chance(often) { format!("    Out.println(\"{{{macro_}! {{ {} }}}}\")\n", asked(r)) } else { String::new() };
    let asking: String = ["told", "told_beside", "marked", "sized", "wraps", "read", "words"].iter().map(|m| asks(&mut r, m)).collect();
    let main = format!("fn main()\n    needs Out\n{{\n    Out.println(\"on\")\n{asking}{shown}}}");
    let written = |all: &[(usize, usize)]| all.iter().map(|(kind, k)| ASKED_ABOUT[*kind].replace('#', &k.to_string())).collect::<Vec<String>>();
    let mut all = written(&own);
    all.insert(r.below(all.len() + 1), main);
    let imports = "use asks.{Large, Small, again, besides, calls, counted, filed, grows, hand, hidden, kept, late, listed, marked, noted, read, seeing, sized, stands, told, told_beside, words, wraps}\n";
    vec![
        ("main.dream".into(), format!("{imports}use side\nuse side.Pair\n\n{}\n", all.join("\n\n"))),
        ("side.dream".into(), format!("{imports}\npub struct Pair {{ a: u32, b: u32 }}\n\n{}\n", written(&others).join("\n\n"))),
        ("asks.dream".into(), ASKS.to_owned()),
        (NOTES.into(), "read (by some) of them 1\n".to_owned()),
    ]
}

fn edit_listed(r: &mut Rng, sources: &mut Sources) {
    edit_some_of(&LISTED, r, sources);
}

fn edit_a_number_in_a_body(r: &mut Rng, text: &str) -> String {
    let places: Vec<usize> = ["+% ", "*% ", "^ "].iter().flat_map(|sign| text.match_indices(sign).map(|(i, sign)| i + sign.len())).filter(|i| text[*i..].starts_with(|c: char| c.is_ascii_digit())).collect();
    if places.is_empty() {
        return edit_body(r, text);
    }
    let at = places[r.below(places.len())];
    let rest = text[at..].trim_start_matches(|c: char| c.is_ascii_digit());
    format!("{}{}{rest}", &text[..at], r.below(100))
}

fn edit_what_is_asked_about(r: &mut Rng, sources: &mut Sources) {
    if r.chance(if sources[0].1.contains(READS_BODIES) { 60 } else { 25 }) {
        let file = r.below(2);
        sources[file].1 = edit_a_number_in_a_body(r, &sources[file].1);
        return;
    }
    match r.below(12) {
        0 => {
            let mut code = sources[..3].to_vec();
            in_a_file(edit_body)(r, &mut code);
            sources.splice(..3, code);
        }
        11 => {
            let (file, traits) = (r.below(2), ["(Small)", "(Large)"]);
            let was = r.below(2);
            sources[file].1 = sources[file].1.replacen(traits[was], traits[1 - was], 1);
        }
        10 => sources[3].1 = format!("read (by {}) of them {}\n", r.pick(&["some", "all", "\"none\""]), r.below(12)),
        1..5 => {
            let mut asked = sources[..2].to_vec();
            in_a_file(edit_body)(r, &mut asked);
            sources.splice(..2, asked);
        }
        _ => {
            let mut asked = sources[..2].to_vec();
            edit_some_of(&ASKED_ABOUT, r, &mut asked);
            sources.splice(..2, asked);
        }
    }
}

fn edit_some_of(kinds: &[&str], r: &mut Rng, sources: &mut Sources) {
    let file = r.below(sources.len());
    let text = sources[file].1.clone();
    let lines: Vec<&str> = text.split('\n').collect();
    let starts = item_starts(&lines);
    if starts.len() < 3 {
        return edit_items(r, sources);
    }
    let mut items: Vec<String> = (0..starts.len()).map(|i| lines[starts[i]..starts.get(i + 1).copied().unwrap_or(lines.len())].join("\n").trim_end().to_owned()).collect();
    let head = lines[..starts[0]].join("\n");
    let (at, to) = (r.below(items.len()), r.below(items.len()));
    match r.below(12) {
        0..4 => {
            let item = items.remove(at);
            items.insert(to, item);
        }
        4 | 5 => items.swap(at, to),
        6 => _ = items.remove(at),
        7 | 8 => {
            let number = r.range(1, 14);
            let kind = r.below(kinds.len());
            items.insert(to, kinds[kind].replace('#', &number.to_string()));
        }
        9 => {
            let names = declared_names(&text);
            if !names.is_empty() {
                let name = names[r.below(names.len())].to_owned();
                let new = format!("{name}{}", r.below(3));
                sources.iter_mut().for_each(|s| s.1 = with_word(&s.1, &name, &new));
                return;
            }
        }
        10 => sources[file].1 = edit_body(r, &text),
        _ => return edit_items(r, sources),
    }
    if sources[file].1 == text {
        sources[file].1 = format!("{head}\n{}\n", items.join("\n\n"));
    }
}

const MODES_OF_LISTED: [&[&str]; 5] = [MODES[0], &["build", "-O"], MODES[2], &["test", "--no-run", "--debug"], MODES[0]];

#[test]
fn builds_after_edits_of_items_that_macros_list_equal_clean_builds() {
    campaign("edits-listed", 24, 12, &MODES_OF_LISTED, edit_listed, a_program_that_lists_its_items);
}

#[test]
fn builds_after_edits_of_what_macros_ask_about_equal_clean_builds() {
    let quick = campaign("edits-asked", 40, 14, &MODES_OF_LISTED, edit_what_is_asked_about, a_program_whose_macros_ask);
    assert!(quick > 0.3, "{quick}");
}

const NO_LINUX: &str = "this system runs no programs for x86_64-linux";
const HAS_BITS_THAT_C_ON_WINDOWS_PUTS_ELSEWHERE: &str = "bit_fields.dream";

#[test]
fn builds_after_edits_of_declarations_of_c_equal_clean_builds() {
    let dir = fresh("edits-foreign-start");
    let corpus: Vec<Sources> = files_in("tests/foreign").iter().filter(|p| !cfg!(windows) || !p.ends_with(HAS_BITS_THAT_C_ON_WINDOWS_PUTS_ELSEWHERE)).map(|p| with_its_assumptions(&dir, alone(p))).collect();
    if cfg!(windows) {
        told::skipped(&format!("edits of {HAS_BITS_THAT_C_ON_WINDOWS_PUTS_ELSEWHERE}"), "C on Windows puts its bits elsewhere");
    }
    remove(&dir);
    let programs = |i: usize| corpus[i % corpus.len()].clone();
    let in_the_program = |edit: fn(&mut Rng, &mut Sources)| {
        move |r: &mut Rng, sources: &mut Sources| {
            let mut program = vec![sources[0].clone()];
            edit(r, &mut program);
            sources[0] = program.remove(0);
        }
    };
    campaign("edits-foreign", 3 * corpus.len(), 8, &MODES, in_the_program(|r, s| in_a_file(edit)(r, s)), programs);
    campaign("edits-foreign-items", 3 * corpus.len(), 12, &ITEM_MODES, in_the_program(edit_items), programs);
}

#[test]
fn debug_builds_after_edits_mostly_compile_what_changed_and_equal_clean_builds() {
    let corpus = corpus_files();
    let quick = campaign("edits-debug", 60, 20, &MODES[..1], in_a_file(edit_body), |i| if i % 6 == 0 { several_modules() } else { by_name(&corpus, i) });
    assert!(quick > 0.8, "{quick}");
}

#[test]
fn checks_after_edits_mostly_look_at_what_changed_and_equal_clean_checks() {
    let corpus = corpus_files();
    let quick = campaign("edits-check", 60, 20, &MODES[2..], in_a_file(edit_body), |i| if i % 6 == 0 { several_modules() } else { by_name(&corpus, i) });
    assert!(quick > 0.8, "{quick}");
}

#[test]
fn optimized_builds_after_edits_mostly_compile_what_changed_and_equal_clean_builds() {
    let corpus = corpus_files();
    let quick = campaign("edits-optimized", 60, 12, &MODES[1..2], in_a_file(edit_body), |i| if i % 6 == 0 { several_modules() } else { by_name(&corpus, i) });
    assert!(quick > 0.75, "{quick}");
}

#[test]
fn builds_made_for_size_equal_clean_builds_after_edits() {
    let corpus = corpus_files();
    campaign("edits-small", 24, 8, &[&["build", "--small", "--target=x86_64-linux"]], in_a_file(edit_body), |i| if i % 3 == 0 { several_modules() } else { by_name(&corpus, i) });
}

#[test]
fn builds_for_processors_before_avx_equal_clean_builds_after_edits() {
    const BEFORE_AVX: [&[&str]; 2] = [&["build", "--debug", "--target=x86_64-linux", "--cpu=x86-64-v2"], &["build", "--release", "--target=x86_64-linux", "--cpu=x86-64-v2"]];
    let corpus = corpus_files();
    let quick = campaign("edits-before-avx", 24, 10, &BEFORE_AVX, in_a_file(edit_body), |i| if i % 3 == 0 { several_modules() } else { by_name(&corpus, i) });
    assert!(quick > 0.7, "{quick}");
}

#[test]
fn an_editor_sees_the_same_errors_and_colors_with_and_without_the_last_state() {
    let corpus = corpus_files();
    let quick = campaign("edits-editor", 40, 20, &[EDITOR], edit_items, |i| if i % 3 == 0 { several_modules() } else { by_name(&corpus, i) });
    assert!(quick > 0.5, "{quick}");
}

#[test]
fn builds_after_edits_of_files_mostly_look_at_what_changed_and_equal_clean_builds() {
    let corpus = corpus_files();
    campaign("edits-files-corpus", 20, 20, &ITEM_MODES, edit_files, |i| by_name(&corpus, i));
    let quick = campaign("edits-files", 40, 20, &ITEM_MODES, edit_files, |_| several_modules());
    assert!(quick > 0.45, "{quick}");
}

#[test]
fn builds_after_edits_of_items_mostly_look_at_what_changed_and_equal_clean_builds() {
    let corpus = corpus_files();
    campaign("edits-items-corpus", 50, 20, &ITEM_MODES, edit_items, |i| by_name(&corpus, i));
    let quick = campaign("edits-items", 30, 20, &ITEM_MODES, edit_items, |_| several_modules());
    assert!(quick > 0.55, "{quick}");
}

#[test]
fn a_step_is_made_once_for_each_edit_also_when_the_build_begins_at_once() {
    let ways: [&[&str]; 8] = [&["build", "--debug"], &["build", "-O"], &["build", "--release"], &["build", "--small"], &["check"], &["run"], &["run", "-O"], &["test"]];
    let root = fresh("steps-made-once");
    par_for(ways.len(), 1, |i| {
        let (how, dir) = (ways[i], root.join(i.to_string()));
        std::fs::create_dir_all(&dir).unwrap();
        for (step, n) in [1, 2, 3, 2, 3].into_iter().enumerate() {
            let file = dir.join("main.dream");
            std::fs::write(&file, format!("fn f(n: u32) -> u32 {{ n *% 9 +% {n} }}\n\nfn main()\n    needs Out\n{{\n    Out.println(\"{{f(3)}}\")\n}}\n\ntest \"f\" {{\n    assert f(0) == {n}\n}}\n")).unwrap();
            std::fs::File::options().append(true).open(&file).unwrap().set_modified(std::time::SystemTime::now() + Duration::from_secs(30)).unwrap();
            for again in 0..3 {
                let out = command(&COMPILER, &dir, how).args(["--time", "main.dream"]).output().unwrap();
                let (said, told) = (String::from_utf8(out.stderr).unwrap(), String::from_utf8(out.stdout).unwrap());
                assert!(out.status.success(), "{how:?} {step} {again}: {said}");
                assert_eq!(how[0] == "run", told.contains(&format!("{}\n", 27 + n)), "{how:?} {step} {again}: {told}");
                let does_something = ["\nload ", "\nparse ", "\ncompare ", "\ncheck "].iter().any(|phase| said.contains(phase));
                assert_eq!(does_something, again == 0, "{how:?}, step {step}, build {again}: {said}");
            }
        }
    });
    remove(&root);
}

#[test]
fn a_run_takes_the_program_that_a_build_has_just_made_and_a_build_that_of_a_run() {
    let root = fresh("build-then-run");
    let build: &[&str] = &["build", "main.dream", "-o", "program"];
    par_for(3, 1, |i| {
        let (mode, dir) = (["-O", "--release", "--small"][i], root.join(i.to_string()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("other.dream"), "pub fn good() -> u32 { 0 }\n\npub fn bad() -> u32 { absent() }\n").unwrap();
        let does = |how: &[&str]| {
            let out = command(&COMPILER, &dir, &how[..1]).args([mode, "--time"]).args(&how[1..]).env("DREAM_EVERYTHING", "0").output().unwrap();
            let (said, told) = (String::from_utf8(out.stderr).unwrap(), String::from_utf8(out.stdout).unwrap());
            (out.status.code(), said.contains("\nlower ") || said.contains("\ncompare "), told, said)
        };
        let run: &[&str] = &["run", "main.dream"];
        for (step, n) in [1, 2, 3, 2].into_iter().enumerate() {
            write_when_free(&dir.join("main.dream"), format!("use other.good\n\nfn f(n: u32) -> u32 {{ n *% 9 +% {n} +% good() }}\n\nfn main()\n    needs Out\n{{\n    Out.println(\"{{f(3)}}\")\n}}\n").as_bytes());
            let ways = if step % 2 == 0 { [build, run, build, run] } else { [run, build, run, build] };
            for (at, how) in ways.into_iter().enumerate() {
                let (code, does_something, told, said) = does(how);
                assert_eq!((code, does_something), (Some(0), at == 0), "{mode} step {step}, {at} {how:?}: {said}");
                assert_eq!(how[0] == "build", said.contains("not checked"), "{mode} step {step}, {at} {how:?}: {said}");
                let told = if how[0] == "run" { told } else { String::from_utf8(Command::new(dir.join("program")).output().unwrap().stdout).unwrap() };
                assert_eq!(told, format!("{}\n", 27 + n), "{mode} step {step}, {at} {how:?}");
            }
            let own = std::fs::read(dir.join("program")).unwrap();
            assert!(command(&COMPILER, &dir, build).args([mode, "--no-cache"]).env("DREAM_EVERYTHING", "0").output().unwrap().status.success());
            assert!(own == std::fs::read(dir.join("program")).unwrap(), "{mode} step {step}: a clean build makes another program");
        }
        write_when_free(&dir.join("main.dream"), b"fn main() { nothing() }\n");
        for (at, how) in [build, run, build].into_iter().enumerate() {
            let (code, does_something, _, said) = does(how);
            assert!(code == Some(1) && said.contains("nothing") && !(does_something && at > 0), "{mode} {at} {how:?}: {said}");
        }
    });
    remove(&root);
}

const FELT_FAR_AWAY: [(&str, &str, &str); 10] = [
    ("services.dream", "    fn put(mut self, line: str)\n        needs Alloc\n    {\n", "    fn put(mut self, line: str)\n        needs Alloc, Io\n    {\n        Io.yield() catch { _ => {} }\n"),
    ("services.dream", "    fn touch(self) {}", "    fn touch(mut self) { self.uses +%= 1 }"),
    ("services.dream", "impl Log for Through {", "pub struct Slow {\n    pub n: u32\n}\nimpl Log for Slow {\n    fn note(mut self, line: str)\n        needs Io\n    {\n        Io.yield() catch { _ => {} }\n        self.n +%= 1\n    }\n}\n\nimpl Log for Through {"),
    ("services.dream", "        needs Store, Rows\n    {\n        Rows.touch()\n", "        needs Store\n    {\n"),
    ("kinds.dream", "pub trait Rate {", "pub struct Loses {}\nimpl Sink for Loses {\n    fn take<T>(self, move x: T, f: fn(move T)) {}\n}\n\npub trait Rate {"),
    ("kinds.dream", "pub struct Fixed {", "use std.sync.Atomic\npub struct Endless {\n    n: Atomic<u32>\n}\nimpl Rate for Endless {\n    fn rate(self) -> u32 { self.n.add(1) }\n}\npub struct Fixed {"),
    ("kinds.dream", "pub struct Fixed {", "pub struct Held {\n    t: Ticket\n}\npub struct Fixed {"),
    ("pool.dream", "    pub fn half(self)", "    pub fn look(self) -> view u64\n        requires self.count > 0\n    {\n        self.at.peek()\n    }\n    pub fn half(self)"),
    ("pool.dream", "    pub fn half(self)", "    pub fn other(self, mut b: Block) { b.at = self.at }\n    pub fn half(self)"),
    ("pool.dream", "@trusted\n", ""),
];

fn edit_far(r: &mut Rng, sources: &mut Sources) {
    if r.chance(20) {
        return edit_items(r, sources);
    }
    let (file, from, to) = FELT_FAR_AWAY[r.below(FELT_FAR_AWAY.len())];
    for text in sources.iter_mut().filter(|s| s.0 == file).map(|s| &mut s.1) {
        *text = if text.contains(to) { text.replacen(to, from, 1) } else { text.replacen(from, to, 1) };
    }
}

#[test]
fn builds_after_edits_that_only_far_code_feels_equal_clean_builds() {
    let start = modules_in("tests/edit_far");
    for (file, from, _) in FELT_FAR_AWAY {
        assert!(start.iter().any(|s| s.0 == file && s.1.contains(from)), "{file}: {from}");
    }
    campaign("edits-far", 24, 20, &[MODES[0], MODES[1], MODES[2], EDITOR], edit_far, |_| start.clone());
}

#[test]
fn a_text_that_a_callee_hands_on_since_an_edit_stays_in_callers_that_were_not_edited() {
    const HANDS_ON: [&str; 2] = ["str from () {\n    to.take(x)\n    \"none\"\n", "str from x {\n    to.take(x)\n    x\n"];
    let start: Sources = [
        ("shown.dream", format!("pub trait Takes {{ fn take(mut self, text: str) }}\n\npub fn put<D: Takes>(x: str, mut to: D) -> {}}}\n", HANDS_ON[0])),
        ("main.dream", "use shown.{Takes, put}\nuse std.alloc.Heap\n\nstruct Page { seen: usize = 0 }\nimpl Takes for Page { fn take(mut self, text: str) { self.seen += text.len } }\n\nfn sum<D: Takes>(mut to: D, n: u32) -> u32\n    needs Alloc\n{\n    var sum = n\n    for b in put(\"number {n}\", mut to).bytes() { sum = sum *% 31 +% b as u32 }\n    sum\n}\n\nfn main() needs Out {\n    provide Alloc = Heap {}\n    var page = Page {}\n    var all = 0u32\n    for n in 0..9 { all = all *% 7 +% sum(mut page, n) }\n    Out.println(\"{all} {page.seen}\")\n}\n".into()),
    ]
    .map(|(file, text)| (file.to_string(), text))
    .into();
    let mut now = start;
    let dir = fresh("edits-lent");
    for (how, step) in [["build", "--debug"], ["build", "--release"]].iter().flat_map(|how| (0..3).map(move |step| (how, step))) {
        now[0].1 = turned(&now[0].1, (HANDS_ON[0], HANDS_ON[1]));
        save(&dir, &now);
        let reused = build_with(command(&COMPILER, &dir, &[]), &dir, how, "--cache=store", "program");
        let clean = build(&dir, how, "--no-cache", "clean");
        assert!(clean.code == Some(0), "{}", clean.describe());
        assert!(reused == clean, "{how:?}, step {step}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
        assert!(reused.quick || step == 0, "{how:?}, step {step}");
        wait_for_new_states(&dir);
    }
    remove(&dir);
}

const OF_HANDLERS: [(&str, &str, &str); 27] = [
    ("shapes.dream", "    fn width(self) -> u32\n", "    fn width(self) -> u32\n    fn depth(self) -> u32 { self.width() +% 1 }\n"),
    ("shapes.dream", "    for d in of { if d.width()", "    for d in of { if d.name().len < 9 && d.width()"),
    ("shapes.dream", "pub struct Dot {}", "pub struct Dot { pub n: u64 = 2 }"),
    ("shapes.dream", "    pub len: u32\n", "    pub len: u32\n    pub more: u64 = 4\n"),
    ("shapes.dream", "    fn width(self) -> u32 { 1 }", "    fn width(self) -> u32 { 2 }"),
    ("shapes.dream", "    fn width(self) -> u32 { 1 }", "    fn width(self) -> u32 { 1 }\n    fn name(self) -> str { \"dot\" }"),
    ("shapes.dream", "pub fn growing(len: u32) -> any Grow", "impl Grow for Dot {\n    fn grow(mut self, by: u32) {}\n    fn size(self) -> u32 { 9 }\n}\n\npub fn growing(len: u32) -> any Grow"),
    ("shapes.dream", "    Line { len }\n", "    if len > 3 { return Line { len: 1 } }\n    Line { len }\n"),
    ("shapes.dream", "pub fn group(title: str) -> Group", "impl Draw for u32 {\n    fn width(self) -> u32 { self }\n}\n\npub fn group(title: str) -> Group"),
    ("shapes.dream", "parts: [Dot {}, ", "parts: [5u32, Dot {}, "),
    ("events.dream", "    pub kind: u32\n", "    pub kind: u32\n    pub at: u64 = 1\n"),
    ("events.dream", "pub fn defaults(mut b: Bus, base: u32)", "pub fn defaults(mut b: Bus, base: u32, more: u32 = 3)"),
    ("events.dream", "    b.on(move |e| e.kind *% base)\n", "    _ = base\n"),
    ("events.dream", "    b.on(move |e| e.kind *% base)\n", "    b.on(move |e| e.kind *% base)\n    let twice = base *% 2\n    b.on(move |e| e.kind *% twice)\n"),
    ("events.dream", "    b.then(move |n| n +% base)\n", "    b.then(move |n| n +% base)\n    b.then(move |n| n ^ base)\n"),
    ("events.dream", "    pub fn send(self, e: Event) -> u32 {", "    pub fn count(self) -> usize { self.handlers.len }\n    pub fn send(self, e: Event) -> u32 {"),
    ("events.dream", "        for a in self.after { sum = a(sum) }\n", "        _ = self.after.len\n"),
    ("events.dream", "{ shape.width() }", "{ shape.width() +% shape.name().len as u32 }"),
    ("events.dream", "pub fn wide(kind: u32, move shape: any Draw)", "pub fn wide(kind: u64, move shape: any Draw)"),
    ("events.dream", "e.kind == kind", "e.kind as u64 == kind as u64"),
    ("main.dream", "    b.on(wide(4, group(\"both\")))\n", "    _ = b.handlers.len\n"),
    ("main.dream", "    b.on(wide(4, group(\"both\")))\n", "    b.on(wide(4, group(\"both\")))\n    b.on(wide(2, Dot {}))\n"),
    ("main.dream", "fn register(mut b: Bus)\n", "fn unused(b: Bus) -> usize { b.handlers.len }\n\nfn register(mut b: Bus)\n"),
    ("main.dream", "    n: Atomic<i64>\n}\n", "    n: Atomic<i64>\n}\n\nstruct Other {\n    n: Atomic<i64>\n}\n\nimpl Count for Other {\n    fn up(self) -> i64 { self.n.add(2) }\n}\n"),
    ("main.dream", "Counter { n: Atomic.new(100) }", "Other { n: Atomic.new(100) }"),
    ("main.dream", "trait Count {\n", "trait Count {\n    fn down(self) -> i64 { self.up() }\n"),
    ("main.dream", "many[0].up() + ", "many[0].down() + "),
];

fn turned(text: &str, (from, to): (&str, &str)) -> String {
    let is_there = text.contains(to) && (to.contains(from) || !text.contains(from));
    if is_there { text.replacen(to, from, 1) } else { text.replacen(from, to, 1) }
}
fn edit_handlers(r: &mut Rng, sources: &mut Sources) {
    if r.chance(20) {
        return if r.chance(50) { edit_items(r, sources) } else { in_a_file(edit)(r, sources) };
    }
    let (file, from, to) = OF_HANDLERS[r.below(OF_HANDLERS.len())];
    for text in sources.iter_mut().filter(|s| s.0 == file).map(|s| &mut s.1) {
        *text = turned(text, (from, to));
    }
}

#[test]
fn builds_after_edits_of_handlers_equal_clean_builds() {
    let start = modules_in("tests/edit_handlers");
    for (file, from, _) in OF_HANDLERS {
        assert!(start.iter().any(|s| s.0 == file && s.1.contains(from)), "{file}: {from}");
    }
    campaign("edits-handlers", 24, 20, &ITEM_MODES, edit_handlers, |_| start.clone());
}

#[test]
fn a_change_of_a_handler_lowers_only_what_names_it() {
    const MOST: usize = 30;
    let start = modules_in("tests/edit_handlers");
    let dir = fresh("handlers-one-by-one");
    let lowered = |how: &str, sources: &Sources| {
        save(&dir, sources);
        let out = command(&COMPILER, &dir, &["build", how, "main.dream", "--time", "--cache=store", "-o", "program"]).output().unwrap();
        wait_for_new_states(&dir);
        let said = String::from_utf8(out.stderr).unwrap();
        let line = said.lines().find(|l| l.starts_with("lower ")).map(|l| l.split_whitespace().skip(3).take(2).collect::<Vec<_>>().join(" "));
        (out.status.success(), line)
    };
    for how in ["--debug", "--release"] {
        let mut changed = 0;
        for change in OF_HANDLERS {
            lowered(how, &start);
            let mut now = start.clone();
            now.iter_mut().filter(|s| s.0 == change.0).for_each(|s| s.1 = turned(&s.1, (change.1, change.2)));
            let (is_built, line) = lowered(how, &now);
            if is_built {
                changed += 1;
                let functions = line.as_ref().and_then(|l| l.strip_suffix(" functions,")).and_then(|n| n.parse::<usize>().ok());
                assert!(functions.is_some_and(|n| n <= MOST), "{how}, {:?}: {line:?}", change.2);
            }
        }
        assert!(changed > 20, "{changed}");
    }
    remove(&dir);
}

fn edit_trust(r: &mut Rng, sources: &mut Sources) {
    const PARTS: [(&str, &str); 6] = [("    invariant ready(words, count) && inside(words, count)\n", ""), ("impl Pool {\n", "impl Copy for Block {}\nimpl Pool {\n"), ("pub struct Block", "@shared\npub struct Block"), ("at.store(first)", "at.add(count).store(first)"), ("class < 17", "class < 18"), ("ready(at, 2)", "ready(at, 1)")];
    let file = r.below(sources.len());
    let text = &mut sources[file].1;
    let (from, to) = PARTS[r.below(PARTS.len())];
    match r.below(3) {
        0 => *text = text.strip_prefix("@trusted\n").map_or_else(|| format!("@trusted\n{text}"), str::to_owned),
        1 => *text = if text.contains(from) { text.replacen(from, to, 1) } else { text.replacen(to, from, 1) },
        _ => *text = edit(r, text),
    }
}

#[test]
fn builds_after_edits_of_trusted_modules_equal_clean_builds() {
    let pool = modules_in("tests/programs/trusted/allocators");
    let wrong = files_in("tests/trusted");
    campaign("edits-trusted", 40, 16, &[MODES[0], MODES[1], MODES[2], EDITOR], edit_trust, |i| if i % 4 != 0 { pool.clone() } else { vec![("main.dream".into(), std::fs::read_to_string(&wrong[i % wrong.len()]).unwrap())] });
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
    remove(&dir);
}

#[test]
fn a_table_whose_functions_become_the_same_and_differ_again_is_linked_as_a_clean_one() {
    let dir = fresh("edits-table");
    let start = "trait Counter {\n    fn unit(self) -> i64\n    fn count(self) -> i64\n}\n\nstruct Small { n: i64 }\nstruct Large { a: i64, b: i64 }\n\nimpl Counter for Small {\n    fn unit(self) -> i64 { 1 }\n    fn count(self) -> i64 { self.n }\n}\n\nimpl Counter for Large {\n    fn unit(self) -> i64 { 2 }\n    fn count(self) -> i64 { self.a + self.b }\n}\n\nfn main()\n    needs Out, Alloc\n{\n    var all: Vec<any Counter> = []\n    all.push(Small { n: 5 })\n    all.push(Large { a: 1, b: 2 })\n    for c in all { Out.println(\"{c.unit() * c.count()}\") }\n}\n";
    let same = start.replace("{ 1 }", "{ 2 }");
    for how in &MODES[..2] {
        for text in [start, &same, start, &same] {
            save(&dir, &vec![("main.dream".into(), text.into())]);
            let mut compiler = command(&COMPILER, &dir, &[]);
            compiler.env("DREAM_SHOW_EVERY_CRASH", "1").env("DREAM_COMPARES_ANSWERS", "1");
            let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build_with(compiler, &dir, how, "--cache=store", "program"));
            assert!(clean.code == Some(0), "{}", clean.describe());
            assert!(reused == clean, "{how:?} of {text}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            wait_for_new_states(&dir);
        }
    }
    remove(&dir);
}

#[test]
fn a_constant_table_follows_what_it_is_worked_out_from() {
    let dir = fresh("edits-worked-out");
    let start = "const STEP: u32 = 3\n\nstruct Pair { a: u32, b: u32 }\n\nfn half(k: u32) -> u32 { k / 2 }\n\nfn squares() -> [u32; 64] {\n    var out = [0u32; 64]\n    for i in 0..64 { out[i] = (i as u32) * STEP + half(1) }\n    out\n}\n\nfn pairs() -> [Pair; 8] {\n    var out = [Pair { a: 0, b: 0 }; 8]\n    for i in 0..8 { out[i] = Pair { a: i as u32, b: SQUARES[i] } }\n    out\n}\n\nconst SQUARES: [u32; 64] = squares()\nconst PAIRS: [Pair; 8] = pairs()\n\nfn at(k: u32) -> u32 { SQUARES[(k % 64) as usize] +% PAIRS[(k % 8) as usize].b }\n\nfn main()\n    needs Out\n{\n    Out.println(\"{at(3)} {at(9)} {PAIRS[5].a}\")\n}\n";
    let steps: [&[(&str, &str)]; 9] = [
        &[],
        &[("at(3)", "at(4)")],
        &[("k / 2", "k * 2")],
        &[("STEP: u32 = 3", "STEP: u32 = 5")],
        &[("{ a: u32, b: u32 }", "{ b: u32, a: u32 }")],
        &[("fn half", "const BEFORE: u32 = 1\n\nfn half")],
        &[("] = squares()", "] = [7u32; 64]")],
        &[("k / 2", "k / 0")],
        &[],
    ];
    for how in &MODES[..2] {
        for step in steps {
            let text = step.iter().fold(start.to_string(), |t, (from, to)| t.replace(from, to));
            assert!(step.is_empty() || text != start);
            save(&dir, &vec![("main.dream".into(), text.clone())]);
            let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, "--cache=store", "program"));
            assert!(clean.code == Some(text.contains("k / 0") as i32), "{}", clean.describe());
            assert!(reused == clean, "{how:?} of {text}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            wait_for_new_states(&dir);
        }
    }
    remove(&dir);
}

#[test]
fn what_a_function_leads_to_is_asked_again_when_one_far_below_it_changes() {
    let dir = fresh("edits-far-below");
    let text = |leaf: &str| {
        let mut text = format!("fn one(n: usize) -> usize {{ n +% 1 }}\nfn two(n: usize) -> usize {{ n +% 2 }}\n\n@noinline\nfn picked(n: usize) -> usize {{\n    let f: fn(usize) -> usize = if n % 2 == 0 {{ one }} else {{ two }}\n    f(n)\n}}\n\n@noinline\nfn leaf(n: usize) -> usize {{\n    {leaf}\n}}\n\n");
        for (name, below) in [("low", "leaf(n) +% if n > 90 { high(n / 2) } else { 0 }"), ("middle", "low(n) +% 1"), ("high", "middle(n) +% 1"), ("beside", "low(n) +% leaf(n)")] {
            text += &format!("@noinline\nfn {name}(n: usize) -> usize {{\n    {below}\n}}\n\n");
        }
        for name in ["high", "beside", "low", "middle", "leaf"] {
            text += &format!("@noinline\nfn turns_{name}(n: usize) -> usize\n    needs Alloc\n{{\n    var sum = 0usize\n    for i in 0..n {{\n        let names: Vec<String> = [\"{{i}}\", \"two\"]\n        sum = sum +% names.len +% {name}(n)\n    }}\n    sum\n}}\n\n");
        }
        text + "fn main()\n    needs Out\n{\n    provide Alloc = Arena {}\n    Out.println(\"{picked(4)} {turns_high(3)} {turns_beside(3)} {turns_low(3)} {turns_middle(3)} {turns_leaf(3)}\")\n}\n"
    };
    let leaves = ["n *% 2", "picked(n)", "n *% 3", "one(n)", "picked(n) +% 1"];
    for how in ["--debug", "--release"].map(|mode| ["build", mode, "-j1"]) {
        for leaf in leaves {
            save(&dir, &vec![("main.dream".into(), text(leaf))]);
            let (clean, reused) = (build(&dir, &how, "--no-cache", "clean"), build(&dir, &how, "--cache=store", "program"));
            assert!(clean.code == Some(0), "{}", clean.describe());
            assert!(reused == clean, "{how:?} of {leaf}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            wait_for_new_states(&dir);
        }
    }
    remove(&dir);
}

#[test]
fn an_edit_of_a_small_function_does_not_lower_what_calls_it() {
    const CALLERS: usize = 30;
    let dir = fresh("edits-below-many");
    let text = |leaf: &str| {
        let mut text = format!("@noinline\nfn leaf(n: usize) -> usize\n    needs Alloc\n{{\n    {leaf}\n}}\n\n");
        for k in 0..CALLERS {
            let below = if k == 0 { "leaf".into() } else { format!("step{}", k - 1) };
            text += &format!("@noinline\nfn step{k}(n: usize) -> usize\n    needs Alloc\n{{\n    var sum = 0usize\n    for i in 0..n {{\n        let names: Vec<String> = [\"{{i}}\", \"two\"]\n        sum += names.len + {below}(n)\n    }}\n    sum\n}}\n\n");
        }
        text + &format!("fn main()\n    needs Out\n{{\n    provide Alloc = Heap {{}}\n    Out.println(\"{{step{}(1)}}\")\n}}\n", CALLERS - 1)
    };
    let leaves = ["n * 2", "n * 3", "n * 5", "let names: Vec<String> = [\"{n}\"]\n    names.len", "let names: Vec<String> = [\"{n}\", \"three\"]\n    names.len", "n * 2"];
    for how in [MODES[0], MODES[1]] {
        for (i, leaf) in leaves.iter().enumerate() {
            save(&dir, &vec![("main.dream".into(), text(leaf))]);
            std::thread::sleep(Duration::from_millis(40));
            let clean = build(&dir, how, "--no-cache", "clean");
            let run = command(&COMPILER, &dir, &[how, &["main.dream", "--cache=store", "--time", "-o", "program"]].concat()).output().unwrap();
            let told = String::from_utf8(run.stderr).unwrap();
            assert!(clean.code == Some(0) && run.status.success(), "{told}{}", clean.describe());
            assert!(std::fs::read(dir.join("program")).ok() == clean.program, "{how:?}, step {i}: the programs differ");
            let lowered: Option<usize> = told.lines().find(|l| l.starts_with("lower ")).and_then(|l| l.split_whitespace().nth(3)?.parse().ok());
            assert!(i == 0 || lowered.is_some_and(|n| n <= 3), "{how:?}, step {i}:\n{told}");
            wait_for_new_states(&dir);
        }
        std::fs::remove_dir_all(dir.join("store")).unwrap();
    }
    remove(&dir);
}

#[test]
fn an_edit_lowers_what_was_given_a_closure_only_where_the_closure_has_changed() {
    const TIMES: &str = "|x| x *% n";
    const GIVES: &str = "|| extra.clone()";
    let dir = fresh("edits-beside-closures");
    let text = "@noinline\nfn each(xs: [u64], f: fn(u64) -> u64) -> u64 {\n    var sum = 0u64\n    for x in xs { sum +%= f(x) }\n    sum\n}\n\n@noinline\nfn twice(xs: [u64], f: fn(u64) -> u64) -> u64 {\n    let back = |x: u64| f(x) ^ f(x +% 1)\n    each(xs, back) +% each(xs, |x| back(x) >> 1)\n}\n\n@noinline\nfn kept(n: u64, make: once fn() -> Vec<u64>) -> u64\n    needs Alloc\n{\n    let all = make()\n    all.len as u64 +% n\n}\n\n@noinline\nfn work(xs: [u64], n: u64) -> u64\n    needs Alloc\n{\n    var extra: Vec<u64> = [n]\n    let wide = n as u8\n    var count = 0u64\n    {first}\n    let sum = twice(xs, {each})\n    let more = kept(n, {make})\n    sum +% more +% count +% wide as u64\n}\n\nfn main()\n    needs Out\n{\n    provide Alloc = Heap {}\n    let xs = [3u64, 5, 8, 13]\n    Out.println(\"{work(xs, 7)} {work(xs[1..], 260)}\")\n}\n";
    let bodies = [
        (99, "extra.push(1)", TIMES, GIVES),
        (4, "extra.push(2)", TIMES, GIVES),
        (4, "extra.push(2)\n    if n > 9 { count += 3 }", TIMES, GIVES),
        (4, "if n > 8 { extra.push(4) }", TIMES, GIVES),
        (4, "extra.push(2)", "|x| x *% n +% 1", GIVES),
        (99, "extra.push(2)", "|x| x *% wide as u64", GIVES),
        (99, "extra.push(2)", "|x| x *% n +% wide as u64", GIVES),
        (99, "extra.push(2)", "|x| { count += 1; x *% n }", GIVES),
        (99, "extra.push(2)", "|x| x *% 3", GIVES),
        (99, "let far = |a: u64| a +% n\n    extra.push(far(1))", TIMES, GIVES),
        (99, "extra.push(2)", TIMES, "move || extra"),
        (99, "extra.push(1)", TIMES, GIVES),
    ];
    for how in [MODES[0], MODES[1]] {
        for (i, (most, first, each, make)) in bodies.iter().enumerate() {
            save(&dir, &vec![("main.dream".into(), text.replace("{first}", first).replace("{each}", each).replace("{make}", make))]);
            let clean = build(&dir, how, "--no-cache", "clean");
            let run = command(&COMPILER, &dir, &[how, &["main.dream", "--cache=store", "--time", "-o", "program"]].concat()).output().unwrap();
            let told = String::from_utf8(run.stderr).unwrap();
            assert!(clean.code == Some(0) && run.status.success(), "{told}{}", clean.describe());
            assert!(std::fs::read(dir.join("program")).ok() == clean.program, "{how:?}, step {i}: the programs differ");
            let lowered: Option<usize> = told.lines().find(|l| l.starts_with("lower ")).and_then(|l| l.split_whitespace().nth(3)?.parse().ok());
            assert!(i == 0 || lowered.is_some_and(|n| n <= *most), "{how:?}, step {i}:\n{told}");
            wait_for_new_states(&dir);
        }
        std::fs::remove_dir_all(dir.join("store")).unwrap();
    }
    remove(&dir);
}

#[test]
fn a_warning_of_lowering_is_told_after_each_edit_and_only_what_was_edited_is_lowered_again() {
    let dir = fresh("edits-warnings-of-lowering");
    let text = "{top}struct Entry { name: String, number: u32 }\n\n@noinline\nfn line(n: usize) -> {line}\n\n@noinline\nfn shown<T: Display>(of: T) -> str\n    needs Alloc\n{\n    \"{of} shown\"\n}\n\n@noinline\nfn sunk(move all: Vec<Entry>) -> usize { all.len }\n\nfn lines(n: usize) -> Iter<usize>\n    needs Alloc\n{\n    for i in 0..n {\n        let names: Vec<String> = [\"{i}\", \"two\"]\n        yield names.len\n    }\n}\n\n@noinline\nfn other(n: usize) -> usize { {other} }\n\nfn main()\n    needs Out\n{\n    provide Alloc = {alloc} {}\n    var sum = 0usize\n    for n in lines(3) { sum += n }\n    Out.println(\"{line(sum)} {other(3)} {sunk([Entry { name: \"x\", number: 1 }])}\")\n    {more}\n}\n";
    let main = |top: &str, line: &str, other: &str, alloc: &str, more: &str| text.replace("{top}", top).replace("{line}", line).replace("{other}", other).replace("{alloc}", alloc).replace("{more}", more);
    let (kept, given_back) = ("str\n    needs Alloc\n{\n    \"{n} entries\"\n}", "String\n    needs Alloc\n{\n    \"{n} entries\".to_string()\n}");
    let (twice, once, none) = ("Out.println(\"{shown(7u8)} {shown(true)}\")", "Out.println(\"{shown(true)}\")", "{}");
    let above = "fn above() -> usize { 1 }\n\n";
    let steps = [
        (main("", kept, "n * 2", "Heap", twice), 2, false),
        (main("", kept, "n * 3", "Heap", twice), 2, true),
        (main(above, kept, "n * 3", "Heap", twice), 2, true),
        (main(above, given_back, "n * 3", "Heap", twice), 1, true),
        (main("", kept, "n * 3", "Heap", once), 2, true),
        (main("", kept, "n * 3", "Heap", none), 1, true),
        (main("", kept, "n * 3", "Heap", twice), 2, true),
        (main("", kept, "n * 3", "Arena", twice), 0, true),
        (main("", kept, "n * 2", "Arena", twice), 0, true),
        (main("", kept, "n * 2", "Heap", twice), 2, true),
    ];
    for how in [MODES[0], MODES[1], MODES[2], &["test", "--no-run", "--debug"][..]] {
        for (i, (text, warnings, is_edit)) in steps.iter().enumerate() {
            let tests = "\ntest \"lines\" {\n    provide Alloc = Heap {}\n    assert line(3).len > 0\n    assert shown(true).len > 0\n}\n";
            save(&dir, &vec![("main.dream".into(), text.clone() + if how[0] == "test" { tests } else { "" })]);
            let clean = build(&dir, how, "--no-cache", "clean");
            let reused = build(&dir, how, "--cache=store", "program");
            assert!(clean.code == Some(0), "{}", clean.describe());
            assert!(reused == clean, "{how:?}, step {i}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            assert!(reused.quick == *is_edit, "{how:?}, step {i}: {}", reused.describe());
            assert!(how[0] == "test" || clean.diagnostics.matches("W0526").count() == *warnings, "{how:?}, step {i}: {}", clean.describe());
            wait_for_new_states(&dir);
        }
    }
    std::fs::remove_dir_all(dir.join("store")).unwrap();
    for n in 5..7 {
        save(&dir, &vec![("main.dream".into(), main("", kept, &format!("n * {n}"), "Heap", twice))]);
        std::thread::sleep(Duration::from_millis(40));
        let run = command(&COMPILER, &dir, &["build", "main.dream", "--debug", "--cache=store", "--time", "-o", "program"]).output().unwrap();
        let text = String::from_utf8(run.stderr).unwrap();
        let lowered = text.lines().find(|l| l.starts_with("lower")).unwrap_or_default();
        assert!(n == 5 || lowered.contains(" 1 functions"), "{text}");
        wait_for_new_states(&dir);
    }
    remove(&dir);
}

#[test]
fn a_text_that_begins_and_ends_to_reach_a_thread_is_built_as_in_a_clean_build() {
    let dir = fresh("edits-texts-of-threads");
    let main = |uses: &str, deep: &str, more: &str| {
        format!("use std.task.TaskIo\n{uses}\ntrait Reads {{\n    fn read(self, text: str) -> usize\n        needs Io\n}}\n\nstruct Calm {{}}\nimpl Reads for Calm {{\n    fn read(self, text: str) -> usize\n        needs Io\n    {{\n        Io.yield() else {{}}\n        text.len\n    }}\n}}\n\nstruct Other {{}}\n{more}\nfn deep(text: str) -> usize\n    needs Io\n{{\n    {deep}\n}}\n\nfn middle<R: Reads>(of: R, text: str) -> usize\n    needs Io\n{{\n    deep(text) + of.read(text)\n}}\n\nfn main()\n    needs Out, Alloc\n{{\n    provide Io = TaskIo.new()\n    let n = Io.map([3u32, 1, 2], 3, |n| middle(Calm {{}}, \"a text of {{n}}\")) catch {{ _ => return }}\n    Out.println(\"{{n:?}}\")\n}}\n")
    };
    let uses = "use std.thread.outside\n";
    let also = "fn also() -> usize\n    needs Io\n{\n    outside(|| 3)\n}\n";
    let of_a_trait = "impl Reads for Other {\n    fn read(self, text: str) -> usize\n        needs Io\n    {\n        outside(|| text.len)\n    }\n}\n";
    let plain = main("", "text.len", "");
    let reaches = main(uses, "outside(|| text.len)", "");
    let steps = [&plain, &reaches, &plain, &main(uses, "text.len", also), &main(uses, "outside(|| text.len)", also), &main(uses, "text.len", also), &main(uses, "text.len", of_a_trait), &plain];
    for how in &MODES[..2] {
        for (i, text) in steps.iter().enumerate() {
            save(&dir, &vec![("main.dream".into(), text.to_string())]);
            let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, "--cache=store", "program"));
            assert!(clean.code == Some(0), "{}", clean.describe());
            assert!(reused == clean, "{how:?}, step {i}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            wait_for_new_states(&dir);
        }
    }
    remove(&dir);
}

#[test]
fn a_function_that_begins_and_ends_to_free_what_it_is_lent_is_built_as_in_a_clean_build() {
    let dir = fresh("edits-by-hand");
    let text = "@trusted\n\nuse std.intrinsics.dispose\n\nstruct Shelf { names: Vec<String> }\n\ntrait Ends {\n    fn end(self)\n        needs Alloc\n}\nstruct Other {}\n{impl}\n@noinline\nfn last(shelf: Shelf)\n    needs Alloc\n{\n    {last}\n}\n\n@noinline\nfn middle(shelf: Shelf)\n    needs Alloc\n{\n    last(shelf)\n}\n\n@noinline\nfn ended<T: Ends>(x: T)\n    needs Alloc\n{\n    x.end()\n}\n\nimpl Ends for Vec<u8> {\n    fn end(self)\n        needs Alloc\n    {\n        {vec}\n    }\n}\n\nfn main()\n    needs Out\n{\n    provide Alloc = Heap {}\n    for i in 0..3usize {\n        let shelf = Shelf { names: [\"name {i}\"] }\n        middle(shelf)\n        let bytes: Vec<u8> = [1, 2, 3]\n        ended(bytes)\n        {other}\n        Out.println(\"{shelf.names.len} {bytes.len}\")\n    }\n}\n";
    let of_other = |body: &str| format!("impl Ends for Other {{\n    fn end(self)\n        needs Alloc\n    {{\n        {body}\n    }}\n}}\n");
    let main = |other: &str, last: &str, vec: &str| text.replace("{impl}", other).replace("{other}", if other.is_empty() { "" } else { "ended(Other {})" }).replace("{last}", last).replace("{vec}", vec);
    let (calm, frees) = (of_other("{}"), of_other("dispose(self)"));
    let steps = [main(&calm, "{}", "{}"), main(&calm, "dispose(shelf)", "{}"), main(&calm, "dispose(shelf)", "dispose(self)"), main(&calm, "{}", "dispose(self)"), main(&frees, "{}", "{}"), main(&frees, "dispose(shelf.names)", "{}"), main(&calm, "{}", "{}"), main("", "{}", "{}"), main(&frees, "{}", "{}"), main("", "{}", "{}"), main("", "{}", "dispose(self)")];
    for how in &MODES[..3] {
        for (i, text) in steps.iter().enumerate() {
            save(&dir, &vec![("main.dream".into(), text.clone())]);
            let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, "--cache=store", "program"));
            assert!(clean.code == Some(0), "{}", clean.describe());
            assert!(reused == clean, "{how:?}, step {i}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            wait_for_new_states(&dir);
        }
    }
    remove(&dir);
}

#[test]
fn a_callback_that_begins_and_ends_to_free_what_it_is_lent_is_built_as_in_a_clean_build() {
    let dir = fresh("edits-by-callback");
    let text = "@trusted\n\nuse std.intrinsics.{align_of, dispose, size_of}\n\nstruct Shelf { names: Vec<String> }\n\n@noinline\nfn made(n: usize) -> Shelf\n    needs Alloc\n{\n    Shelf { names: [\"name {n}\"] }\n}\n\n@noinline\nfn own(act: fn(Shelf))\n    needs Alloc\n{\n    let shelf = made(3)\n    act(shelf)\n}\n\n@noinline\nfn number(n: usize) -> usize\n    needs Alloc\n{\n    {number}\n}\n\n@noinline\nfn last(shelf: Shelf)\n    needs Alloc\n{\n    {last}\n}\n\nfn main()\n    needs Out\n{\n    provide Alloc = Heap {}\n    var sum = 0usize\n    for i in 0..3usize {\n        own(|s| {act})\n        let names = [[\"{i}\"], [\"two\"]]\n        sum += number(i) % 2 + names.len\n    }\n    Out.println(\"{sum}\")\n}\n";
    let main = |act: &str, last: &str, number: &str| text.replace("{act}", act).replace("{last}", last).replace("{number}", number);
    let address = "Alloc.alloc(size_of<u64>(), align_of<u64>()).address()";
    let steps = [main("{}", "{}", "n"), main("dispose(s)", "{}", "n"), main("last(s)", "{}", "n"), main("last(s)", "dispose(shelf)", "n"), main("last(s)", "dispose(shelf)", address), main("last(s)", "{}", address), main("{}", "dispose(shelf)", "n"), main("dispose(s)", "{}", address), main("{}", "{}", "n")];
    for how in &MODES[..3] {
        for (i, text) in steps.iter().enumerate() {
            save(&dir, &vec![("main.dream".into(), text.clone())]);
            let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, "--cache=store", "program"));
            assert!(clean.code == Some(0), "{}", clean.describe());
            assert!(reused == clean, "{how:?}, step {i}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            wait_for_new_states(&dir);
        }
    }
    remove(&dir);
}

#[test]
fn a_type_that_gets_another_name_while_a_question_about_it_is_kept_is_built_as_in_a_clean_build() {
    let dir = fresh("edits-named-anew");
    let text = "use std.json.Json\nuse std.task.{Channel, SendError, TaskIo}\n\ntrait Job: Json + Owned {\n    type Answer: Owned\n    fn work(self, attempt: u32) -> Self.Answer\n        needs Io, Alloc\n        fails Again\n}\n\nstruct Again {}\n\nenum Outcome<J: Job> { Lost(J) }\n\nstruct Queue<J: Job> {\n    waiting: Channel<Queued<J>>\n    finished: Channel<Outcome<J>>\n    retries: u32\n}\n\nimpl<J: Job> Queue<J> {\n    fn new(room: usize, retries: u32) -> Queue<J>\n        needs Alloc\n        requires room > 0\n    {\n        Queue { waiting: Channel.new(room), finished: Channel.new(room), retries }\n    }\n    fn Queue(self)\n        needs Io, Alloc\n        fails SendError\n    {\n        while self.waiting.receive()? is Some(next) {\n            let Queued { job, attempts } = move next\n            let answer = job.work(attempts) else {\n                continue\n            }\n        }\n    }\n}\n\n@derive(Json)\nstruct Count { text: String, failing: u32 }\n\nimpl Job for Count {\n    type Answer = Vec<String>\n    fn work(self, attempt: u32) -> Vec<String>\n    {\n        var words: Vec<String> = []\n        words\n    }\n}\n\nfn main()\n    needs Out, Io, Alloc\n{\n    let queue: Queue<Count> = Queue.new(8, 2)\n    Io.scope(|mut tasks| {\n        for _ in 0..2 { tasks.spawn(|| { queue.Queue()? }) }\n    }) catch { _ => Out.println(\"closed\") }\n}\n\nstruct Queued<J> { job: J, attempts: u32 }\n";
    for how in &MODES {
        for (i, name) in ["Count", "Tally", "Count", "Other"].iter().enumerate() {
            save(&dir, &vec![("main.dream".into(), text.replace("Count", name))]);
            let mut compiler = command(&COMPILER, &dir, &[]);
            compiler.env("DREAM_SHOW_EVERY_CRASH", "1").env("DREAM_COMPARES_ANSWERS", "1");
            let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build_with(compiler, &dir, how, "--cache=store", "program"));
            assert!(clean.code == Some(0), "{}", clean.describe());
            assert!(reused == clean, "{how:?}, step {i}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            wait_for_new_states(&dir);
        }
    }
    remove(&dir);
}

#[test]
fn an_invariant_is_checked_again_when_a_function_it_calls_is_declared_in_another_way() {
    let dir = fresh("edits-invariant-proven");
    let text = "struct Total {\n    sum: i64\n    invariant self.sum == total_of(self.sum)\n}\n\n{total}\n\nfn main()\n    needs Out\n{\n    var t = Total { sum: 1 }\n    t.sum = 2\n    Out.println(\"{t.sum}\")\n}\n";
    let right = "fn total_of(v: i64) -> i64 { v }";
    let steps = [(right, true), ("fn total_of(v: i64) -> i32 { v as i32 }", false), (right, true), ("fn total_of(v: i64) -> i64 requires v > 5 { v }", false), (right, true), ("fn total_of(v: i64) -> i64 { v +% 1 }", false), (right, true), ("fn total_of(v: i64, w: i64) -> i64 { v }", false), (right, true)];
    for how in &MODES {
        for (i, (total, is_right)) in steps.iter().enumerate() {
            save(&dir, &vec![("main.dream".into(), text.replace("{total}", total))]);
            let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, "--cache=store", "program"));
            assert!((clean.code == Some(0)) == *is_right, "step {i}: {}", clean.describe());
            assert!(reused == clean, "{how:?}, step {i}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            wait_for_new_states(&dir);
        }
    }
    remove(&dir);
}

#[test]
fn a_closure_that_begins_and_ceases_to_change_what_it_is_given_is_built_as_in_a_clean_build() {
    let dir = fresh("edits-changing-closure");
    let text = "struct Big { xs: [i64; 25], k: i64 }\n\n@noinline\nfn read(b: Big) -> i64 { b.k + b.xs[3] }\n\n@noinline\nfn given(b: Big, f: fn(Big) -> i64) -> i64 { f(b) }\n\n@noinline\nfn total(mut all: Vec<Big>, n: i64) -> i64 {\n    let go = |b: Big| {\n        {body}\n        read(b) + n\n    }\n    go(all[0]) + given(all[0], go)\n}\n\nfn main()\n    needs Out, Alloc\n{\n    var all: Vec<Big> = [Big { xs: [2; 25], k: 3 }]\n    for i in 0..3i64 { Out.println(\"{total(mut all, i)}\") }\n    Out.println(\"{all[0].k}\")\n}\n";
    let (reads, changes, replaces) = ("let _ = all[0].k", "all[0].k += 90", "all[0] = Big { xs: [9; 25], k: n }");
    for how in &MODES[..3] {
        for (i, body) in [reads, changes, reads, replaces, changes, "let _ = n", replaces].iter().enumerate() {
            save(&dir, &vec![("main.dream".into(), text.replace("{body}", body))]);
            let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, "--cache=store", "program"));
            assert!(clean.code == Some(0), "{}", clean.describe());
            assert!(reused == clean, "{how:?}, step {i}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            wait_for_new_states(&dir);
        }
    }
    remove(&dir);
}

#[test]
fn an_iterator_that_begins_and_ceases_to_clean_up_is_ended_as_in_a_clean_build() {
    let dir = fresh("edits-cleaning-iterator");
    let text = "use std.refs.Ref\n\nfn noted(k: u32, open: Ref<u32>) -> Iter<u32> {\n    open.set(open.get() + 1)\n    {body}\n    yield k\n    yield k + 1\n}\n\nfn anew(k: u32, open: Ref<u32>) -> u32 {\n    var it\n    it = noted(k, open)\n    var sum = 0u32\n    for t in 0..3u32 {\n        sum += it.next() else { 0 }\n        it = noted(k + t, open)\n        sum += open.get()\n    }\n    sum\n}\n\nfn main() needs Out {\n    provide Alloc = Heap {}\n    let open = Ref.new(300u32)\n    let sum = anew(4, open)\n    Out.println(\"{sum} {open.get()}\")\n}\n";
    let (none, late) = ("let _ = k", "defer open.set(open.get() - 1)");
    for how in &MODES[..3] {
        for (i, body) in [none, late, none, "defer open.set(open.get() - 2)", "let _ = open"].iter().enumerate() {
            save(&dir, &vec![("main.dream".into(), text.replace("{body}", body))]);
            let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, "--cache=store", "program"));
            assert!(clean.code == Some(0), "{}", clean.describe());
            assert!(reused == clean, "{how:?}, step {i}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            wait_for_new_states(&dir);
        }
    }
    remove(&dir);
}

#[test]
fn a_place_of_nobody_that_is_lent_and_an_index_that_changes_what_is_assigned_are_built_as_in_clean_builds() {
    let dir = fresh("edits-places-of-nobody");
    let spots = std::fs::read_to_string(repository().join("tests/programs/trusted/places_kept_as_numbers/spots.dream")).unwrap();
    let text = "use spots.{address, held_at}\n\nstruct Big { xs: [i64; 25], k: i64 }\n\n@noinline\nfn poke(at: u64) -> i64 {\n    held_at<Big>(at) = Big { xs: [900; 25], k: 900 }\n    0\n}\n\n{spot}\n\n@noinline\nfn first(b: Big, n: i64) -> i64 { b.k + b.xs[3] + n }\n\nfn main()\n    needs Out\n{\n    var seen = Big { xs: [2; 25], k: 2 }\n    var own = Big { xs: [3; 25], k: 3 }\n    let at = address(mut seen)\n    var row = [Big { xs: [0; 25], k: 0 }]\n    Out.println(\"{first({given}, {later})}\")\n    row[{index}] = own\n    Out.println(\"{row[0].k} {own.k}\")\n}\n";
    let known = ("fn spot(mut own: Big) -> mut Big { own }", "spot(mut own)");
    let unknown = ("fn spot(at: u64) -> mut Big { held_at(at) }", "spot(at)");
    let main = |spot: (&str, &str), later: &str, index: &str| text.replace("{spot}", spot.0).replace("{given}", spot.1).replace("{later}", later).replace("{index}", index);
    let changes = "{ own.k = 7; 0 }";
    let steps = [main(known, "poke(at)", "0"), main(unknown, "poke(at)", "0"), main(unknown, "1", changes), main(known, "1", changes), main(known, "1", "poke(at) as usize"), main(unknown, "poke(at)", "0"), main(known, "poke(at)", "0")];
    for how in &MODES[..2] {
        for (i, text) in steps.iter().enumerate() {
            save(&dir, &vec![("main.dream".into(), text.clone()), ("spots.dream".into(), spots.clone())]);
            let how = [how, &["--accept-assume"][..]].concat();
            let (clean, reused) = (build(&dir, &how, "--no-cache", "clean"), build(&dir, &how, "--cache=store", "program"));
            assert!(clean.code == Some(0), "{}", clean.describe());
            assert!(reused == clean, "{how:?}, step {i}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            wait_for_new_states(&dir);
        }
    }
    remove(&dir);
}

#[test]
fn what_a_missing_import_would_be_written_before_is_told_as_in_a_clean_build() {
    let dir = fresh("edits-place-of-an-import");
    let of_a_header = "fn main()\n    needs Out, Users\n{\n    Out.println(\"a\")\n}\n";
    let of_a_body = "fn main()\n    needs Out\n{\n    let all: HashMap<u32, u32>? = none\n    Out.println(\"a\")\n}\n";
    let heads = ["// one\n\n", "*/ one\n\n", "// one\n\n", "// one\n", "// one\n\n// two\n", "/* one */\n\n", "", "use std.math\n\n", "// one\n\nuse std.math\n\n", "// one\n\n"];
    for text in [of_a_header, of_a_body] {
        for (i, head) in heads.iter().enumerate() {
            save(&dir, &vec![("main.dream".into(), format!("{head}{text}"))]);
            let mut again = command(&COMPILER, &dir, &[]);
            again.env("DREAM_REFRESH", "always");
            let (clean, reused) = (build(&dir, MODES[2], "--no-cache", "clean"), build_with(again, &dir, MODES[2], "--cache=store", "program"));
            assert!(clean.code == Some(1), "{}", clean.describe());
            assert!(reused == clean, "step {i}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            wait_for_new_states(&dir);
        }
    }
    remove(&dir);
}

#[test]
fn a_trait_that_gains_and_loses_an_impl_that_waits_is_built_as_in_a_clean_build() {
    let dir = fresh("edits-impls-that-wait");
    let trusted = |name: &str| std::fs::read_to_string(repository().join("tests/programs/trusted/coroutines_that_wait_behind_any").join(name)).unwrap();
    let text = "use turns.{beside, pause}\n\ntrait Rest { fn rest(self) }\n\nstruct Quiet {}\n\nimpl Rest for Quiet { fn rest(self) {} }\n\nstruct Pauses { n: usize }\n\n{impl}@noinline\nfn row(base: usize, i: usize) -> Vec<Vec<usize>>\n    needs Alloc\n{ [[base, i, base + i].to_vec(), [i, base].to_vec()] }\n\n@noinline\nfn make() -> any Rest\n    needs Alloc\n{ {it} }\n\n@noinline\nfn hidden() -> usize\n    needs Alloc\n{\n    var wrong = 0usize\n    for t in 0..30usize {\n        let all = row(5000, t)\n        make().rest()\n        if all[0][2] != 5000 + t || all[1][1] != 5000 { wrong += 1 }\n    }\n    wrong\n}\n\n@noinline\nfn open<T: Rest>(x: T) -> usize\n    needs Alloc\n{\n    var wrong = 0usize\n    for t in 0..30usize {\n        let all = row(5000, t)\n        x.rest()\n        if all[0][2] != 5000 + t || all[1][1] != 5000 { wrong += 1 }\n    }\n    wrong\n}\n\nfn main()\n    needs Out\n{\n    provide Alloc = Arena {}\n    var wrong = 0usize\n    var mine: Vec<Vec<Vec<usize>>> = []\n    beside(100, || { mine.push(row(7000, mine.len)) }, || { wrong = hidden() + open({it}) })\n    var broken = 0usize\n    for (i, m) in mine.iter().enumerate() { if m[0][2] != 7000 + i || m[1][1] != 7000 { broken += 1 } }\n    Out.println(\"{wrong} {broken} {mine.len}\")\n}\n";
    let main = |that_waits: &str, it: &str| text.replace("{impl}", that_waits).replace("{it}", it);
    let (quiet, waits) = ("impl Rest for Pauses { fn rest(self) {} }\n\n", "impl Rest for Pauses { fn rest(self) { pause() } }\n\n");
    let steps = [main("", "Quiet {}"), main(waits, "Quiet {}"), main(waits, "Pauses { n: 1 }"), main("", "Quiet {}"), main(quiet, "Pauses { n: 1 }"), main(waits, "Pauses { n: 1 }"), main(waits, "Quiet {}")];
    for how in &MODES[..2] {
        for (i, text) in steps.iter().enumerate() {
            save(&dir, &vec![("main.dream".into(), text.clone()), ("turns.dream".into(), trusted("turns.dream")), ("dream.assume".into(), trusted("dream.assume"))]);
            let how = [how, &["--accept-assume"][..]].concat();
            let (clean, reused) = (build(&dir, &how, "--no-cache", "clean"), build(&dir, &how, "--cache=store", "program"));
            assert!(clean.code == Some(0), "{}", clean.describe());
            assert!(reused == clean, "{how:?}, step {i}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            wait_for_new_states(&dir);
        }
    }
    remove(&dir);
}

#[test]
fn a_program_that_c_begins_and_ceases_to_enter_is_built_as_a_clean_one() {
    let dir = fresh("edits-doors");
    let text = "@trusted\n\nuse std.c.Foreign\nuse std.lock.Lock\n\nforeign \"c\" {\n    fn abs(x: i32) -> i32\n    fn signal(number: i32, run: foreign fn(i32)) -> usize\n    fn qsort_r(mut all: [i32], count: usize, bytes: usize, by: fn(view i32, view i32, user) -> i32, user)\n}\n\n@noinline\nfn change(total: Lock<u64>, by: u64) { total.change(|mut n| n +%= by) }\n\n{entry}fn main()\n    needs Out, Alloc, Foreign\n{\n    let total = Lock.new(0u64)\n    {called}\n    change(total, abs(-3) as u64)\n    Out.println(\"{total.read(|n| n)}\")\n}\n";
    let hears = "foreign fn hears(number: i32) {}\n\n";
    let sort = if cfg!(windows) { "qsort_s" } else { "qsort_r" };
    let text = if cfg!(windows) { text.replace("qsort_r", sort).replace("fn(view i32, view i32, user)", "fn(user, view i32, view i32)") } else { text.into() };
    let main = |called: &str, entry: &str| text.replace("{called}", called).replace("{entry}", entry);
    let (plain, signal, sorts) = (main("", ""), main("signal(10, hears)", hears), main(&format!("var all = [2i32, 1]\n    {sort}(mut all, 2, 4, |a, b| a - b)"), ""));
    let another = main("signal(10, hears)\n    let small = Lock.new(1u8)\n    small.change(|mut n| n = 2)", hears);
    let steps = [&plain, &signal, &another, &plain, &sorts, &main("abs(1)", hears), &signal, &sorts, &plain];
    for how in &MODES[..2] {
        for (i, text) in steps.iter().enumerate() {
            save(&dir, &vec![("main.dream".into(), text.to_string())]);
            let how = [how, &["--accept-assume"][..]].concat();
            let (clean, reused) = (build(&dir, &how, "--no-cache", "clean"), build(&dir, &how, "--cache=store", "program"));
            assert!(clean.code == Some(0), "{}", clean.describe());
            assert!(reused == clean, "{how:?}, step {i}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            wait_for_new_states(&dir);
        }
    }
    remove(&dir);
}

#[test]
fn a_default_that_begins_and_ceases_to_be_all_zeros_is_built_as_a_clean_one() {
    let dir = fresh("edits-defaults");
    let main = "use rows.Row\nuse lists.{longer, many, over}\n\nfn main()\n    needs Out, Alloc\n{\n    var all = many<Row>(100)\n    longer(mut all, 5000)\n    over(mut all[..50])\n    var sum = 0u64\n    for x in all { sum += x.b as u64 + x.c.to_bits() }\n    Out.println(\"{sum}\")\n}\n";
    let lists = "pub fn many<T: Copy + Default>(n: usize) -> Vec<T>\n    needs Alloc\n{\n    [T.default(); n]\n}\npub fn longer<T: Copy + Default>(mut all: Vec<T>, n: usize) needs Alloc { all.resize(n, T.default()) }\npub fn over<T: Copy + Default>(mut all: [T]) { all.fill(T.default()) }\n";
    let rows = |b: &str, c: &str, end: &str| format!("pub struct Row {{ pub a: [u32; 8], pub b: u32, pub c: f64 }}\nconst B: u32 = {b}\nfn made(b: u32) -> Row {{ Row {{ a: [0; 8], b, c: {c} }} }}\nimpl Default for Row {{ fn default() -> Row {{ {end} }} }}\n");
    let steps = [rows("0", "0.0", "made(B)"), rows("1", "0.0", "made(B)"), rows("0", "0.0", "made(B)"), rows("0", "-0.0", "made(B)"), rows("0", "0.0", "made(0)"), rows("0", "0.0", "made(7)"), rows("0", "0.0", "Row { b: B, ..made(0) }"), rows("3", "0.0", "Row { b: B, ..made(0) }"), rows("3", "0.0", "made(0)")];
    let mut said = vec![];
    for how in &MODES[..2] {
        for (i, text) in steps.iter().enumerate() {
            save(&dir, &vec![("main.dream".into(), main.to_string()), ("lists.dream".into(), lists.to_string()), ("rows.dream".into(), text.clone())]);
            let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, "--cache=store", "program"));
            assert!(clean.code == Some(0), "{}", clean.describe());
            assert!(reused == clean, "{how:?}, step {i}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            said.push(clean.program);
            wait_for_new_states(&dir);
        }
    }
    said.dedup();
    assert!(said.len() > steps.len(), "the steps make no difference");
    remove(&dir);
}

#[test]
fn a_program_that_no_longer_speaks_c_is_linked_as_a_clean_one() {
    let dir = fresh("edits-no-more-c");
    let main = |body: &str| format!("fn main()\n    needs Out\n{{\n    {body}\n    Out.println(\"a\")\n}}\n");
    let plain = main("");
    let speaks = [format!("foreign \"c\" {{\n    fn labs(a: i64) -> i64\n}}\n{plain}"), format!("use std.c\n{plain}"), format!("foreign struct Pair {{ a: i32 }}\n{plain}"), main("let f: ?foreign fn(i32) -> i32 = none")];
    for (i, text) in speaks.iter().enumerate() {
        for how in &MODES[..2] {
            let cache = format!("--cache=store{i}{}", how.len());
            for now in [text, &text.replace("println", "print"), &plain, text] {
                save(&dir, &vec![("main.dream".into(), now.clone())]);
                let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, &cache, "program"));
                assert!(reused == clean, "{how:?} of {now}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            }
        }
    }
    remove(&dir);
}

#[test]
fn a_program_that_begins_and_ends_to_move_tasks_is_built_as_a_clean_one() {
    let dir = fresh("edits-cores");
    let main = |uses: &str, io: &str| {
        format!("{uses}fn main()\n    needs Out, Alloc\n{{\n    provide Io = {io}\n    let got = Io.map([3u32, 1, 2], 3, |n| {{ Io.yield()?; n * 2 }}) catch {{ _ => return }}\n    Out.println(\"{{got:?}}\")\n}}\n")
    };
    let plain = main("use std.task.TaskIo\n", "TaskIo.new()");
    let moves = main("use std.alloc.SharedArena\nuse std.cores.Cores\n", "Cores.new(2)").replace("needs Out, Alloc\n{\n", "needs Out\n{\n    provide Alloc = SharedArena.new()\n");
    let names = format!("use std.cores\n{plain}");
    for how in &MODES[..2] {
        let cache = format!("--cache=store{}", how.len());
        for text in [&plain, &moves, &plain, &names, &moves, &names, &plain] {
            save(&dir, &vec![("main.dream".into(), text.clone())]);
            let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, &cache, "program"));
            assert!(reused == clean, "{how:?} of {text}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            assert!(clean.diagnostics.is_empty(), "{}", clean.describe());
        }
    }
    remove(&dir);
}

#[test]
fn a_text_with_a_value_that_never_comes_is_built_with_a_cache_too() {
    let dir = fresh("edits-never");
    for (how, step) in [(MODES[1], 1), (MODES[1], 2), (MODES[0], 1), (MODES[2], 2)] {
        save(&dir, &vec![("main.dream".into(), format!("fn main()\n    needs Out\n{{\n    var n = 1\n    let a = loop {{ n ^= {step} }}\n    Out.println(\"{{a}}\")\n}}\n"))]);
        let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, "--cache=store", "program"));
        assert!(reused == clean && clean.code == Some(0), "{step}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
        wait_for_new_states(&dir);
    }
    remove(&dir);
}

#[test]
fn what_std_asks_about_size_is_answered_after_an_edit_too() {
    let dir = fresh("edits-size");
    let main = |n: usize, sorts: &str| format!("fn times(n: u32) -> u32 {{ n * {n} }}\n\nfn main()\n    needs Out, Alloc\n{{\n    var c = [3u32, 1, times(2)]\n{sorts}    Out.println(\"{{c:?}}\")\n}}\n");
    let how = MODES[1];
    for (n, sorts) in [(1, ""), (2, "    c.sort_by(|a, b| b.cmp(a))\n"), (3, "    c.sort_by(|a, b| b.cmp(a))\n"), (4, "    c.sort()\n")] {
        save(&dir, &vec![("main.dream".into(), main(n, sorts))]);
        let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, "--cache=store", "program"));
        assert!(reused == clean && clean.code == Some(0), "{n}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
        wait_for_new_states(&dir);
    }
    remove(&dir);
}

#[test]
fn functions_of_std_that_are_the_same_are_one_after_an_edit_too() {
    let dir = fresh("edits-the-same");
    let main = |told: &str| format!("fn check(all: Vec<u32>) -> u32\n    needs Alloc\n{{\n    var a = all.clone()\n    a.sort()\n    var b = all.clone()\n    b.sort_by(|x, y| x.cmp(y))\n    {told}\n}}\n\nfn main()\n    needs Out, Alloc\n{{\n    var x = 7u32\n    let all: Vec<u32> = (0..5000)\n        .map(|_| {{\n            x = x *% 1664525 +% 1013904223\n            x >> 8\n        }})\n        .collect()\n    Out.println(\"{{check(all)}}\")\n}}\n");
    for how in &MODES[..2] {
        for told in ["a[0] + b[1]", "a[1] + b[0]", "a[2] ^ b[3]", "a[0] + b[1]"] {
            save(&dir, &vec![("main.dream".into(), main(told))]);
            let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, "--cache=store", "program"));
            assert!(reused == clean && clean.code == Some(0), "{how:?}, {told}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            wait_for_new_states(&dir);
        }
    }
    remove(&dir);
}

#[test]
fn a_type_that_becomes_and_ceases_to_be_unlawful_is_built_as_in_a_clean_build() {
    let dir = fresh("edits-unlawful");
    let kinds = |eq: &str, inner: &str| {
        let ordered = "impl Ord for Odd {\n    fn cmp(self, other: Odd) -> Ordering { self.a.cmp(other.a) }\n}\npub trait Keyed {\n    type Key: Ord\n    fn key(self) -> Self.Key\n}\n";
        format!("pub struct Fair {{ pub a: i64, pub b: i64 }}\nimpl Eq for Fair {{\n    fn eq(self, other: Fair) -> bool {{ self.a == other.a }}\n}}\nimpl Ord for Fair {{\n    fn cmp(self, other: Fair) -> Ordering {{ self.a.cmp(other.a) }}\n}}\npub struct Odd {{ pub a: i64, pub b: i64 }}\nimpl Eq for Odd {{\n    fn eq(self, other: Odd) -> bool {{ {eq} }}\n}}\n{ordered}pub struct Outer {{ pub inner: {inner} }}\nimpl Eq for Outer {{\n    fn eq(self, other: Outer) -> bool {{ self.inner == other.inner }}\n}}\nimpl Ord for Outer {{\n    fn cmp(self, other: Outer) -> Ordering {{ self.inner.cmp(other.inner) }}\n}}\nimpl Keyed for i64 {{\n    type Key = {inner}\n    fn key(self) -> {inner} {{ {inner} {{ a: 1, b: self }} }}\n}}\n")
    };
    let places = "use kinds.Keyed\npub fn place<T: Ord>(x: T, y: T) -> usize\n    ensures result < 3\n{\n    if x < y { 0 } else if y < x { 1 } else if x == y { 2 } else { 4000000000 }\n}\npub fn keyed<T: Keyed>(x: T, y: T) -> usize\n    ensures result < 3\n{\n    let (x, y) = (x.key(), y.key())\n    if x < y { 0 } else if y < x { 1 } else if x == y { 2 } else { 4000000000 }\n}\n";
    let uses = |body: &str| format!("use kinds.Odd\nuse kinds.Fair\nuse kinds.Outer\nuse places.place\nuse places.keyed\nservice Place {{\n    fn place() -> usize\n        ensures result < 3\n}}\nstruct Held<T> {{ x: T, y: T }}\nimpl<T: Ord> Place for Held<T> {{\n    fn place(self) -> usize {{ place(self.x, self.y) }}\n}}\nstruct Spot {{ at: usize\n    invariant at < 3\n}}\nfn spot<T: Ord>(x: T, y: T) -> Spot {{ Spot {{ at: place(x, y) }} }}\nfn read(s: Spot) -> i64 {{ [10i64, 20, 30][s.at] }}\nfn here() -> i64 needs Place {{ [10i64, 20, 30][Place.place()] }}\npub fn at(b: i64) -> i64 {{\n    let table = [10i64, 20, 30]\n    {body}\n}}\n");
    let main = "use uses.at\nfn main() needs Out {\n    Out.println(\"{at(1)} {at(2)}\")\n}\n";
    let bodies = ["table[place(Odd { a: 1, b: 1 }, Odd { a: 1, b })]", "table[keyed(1, b)]", "table[place((1i64, Odd { a: 1, b: 1 }), (1i64, Odd { a: 1, b }))]", "provide Place = Held { x: Odd { a: 1, b: 1 }, y: Odd { a: 1, b } }\n    here() + table[0]", "read(spot(Odd { a: 1, b: 1 }, Odd { a: 1, b })) + table[0]"];
    let (fair, odd) = ("self.a == other.a", "self.a == other.a && self.b == other.b");
    let states = [(fair, "Odd"), (odd, "Odd"), (odd, "Fair"), (odd, "Odd"), (fair, "Odd"), (fair, "Fair"), (odd, "Fair"), (odd, "Odd")];
    for (i, body) in bodies.iter().enumerate() {
        for how in &MODES[..2] {
            let cache = format!("--cache=store{i}{}", how.len());
            for (eq, inner) in states {
                save(&dir, &vec![("main.dream".into(), main.into()), ("kinds.dream".into(), kinds(eq, inner)), ("places.dream".into(), places.into()), ("uses.dream".into(), uses(body))]);
                let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, &cache, "program"));
                assert!(reused == clean, "{how:?} of {body} with {eq} and {inner}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
                let is_refused = eq == odd && i > 2;
                assert!(clean.code == Some(is_refused as i32), "{how:?} of {body} with {eq} and {inner}\n{}", clean.describe());
                if is_refused {
                    continue;
                }
                if how.contains(&"--target=x86_64-linux") && !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
                    told::skipped(&format!("the run of what {how:?} built"), NO_LINUX);
                    continue;
                }
                let ran = Command::new(dir.join("program")).output().unwrap();
                let is_broken = eq == odd && (i != 1 || inner == "Odd");
                assert_eq!(ran.status.success(), !is_broken, "{how:?} of {body} with {eq} and {inner}: {}", String::from_utf8_lossy(&ran.stderr));
            }
        }
    }
    remove(&dir);
}

#[test]
fn memory_that_gets_and_loses_a_type_of_c_is_built_as_in_a_clean_build() {
    let dir = fresh("edits-made-here");
    let makes = |head: &str, at: &str| format!("@trusted\n\nforeign \"c\" {{\n    pub type Thing\n}}\npub struct Held {{\n    pub at: ptr<Thing>?\n    pub n: usize\n}}\n{head}pub fn made(n: usize) -> (Held, String) needs Alloc {{\n    let p = Alloc.alloc(8, 8).cast<usize>()\n    p.store(n)\n    (Held {{ at: {at}, n }}, \"t{{n}}\")\n}}\n");
    let uses = "use makes.{Held, made}\npub fn best(n: usize) -> Held needs Alloc {\n    var best = made(1).0\n    for i in 2..n {\n        let h = made(i).0\n        if i == 3 { best = move h }\n    }\n    best\n}\n";
    let main = "use std.alloc.Arena\nuse uses.best\nfn main() needs Out {\n    provide Alloc = Arena.new(4096)\n    Out.println(\"{best(6).n}\")\n}\n";
    let by = "use std.intrinsics.ptr_to_int\nuse std.memory.aligned\nfn seen_as<T>(p: ptr<usize>) -> ptr<T>? from p\n    requires aligned<T>(ptr_to_int(p))\n{ Some(p.cast<T>()) }\n";
    let unused = "pub fn other(n: usize) -> Held needs Alloc { Held { at: Some(Alloc.alloc(8, 8).cast<Thing>()), n } }\n";
    let states = [("", "None"), ("", "Some(p.cast<Thing>())"), ("", "None"), (by, "None"), (by, "seen_as<Thing>(p)"), (by, "None"), (unused, "None"), ("", "None")];
    for how in &MODES[..2] {
        let cache = format!("--cache=store{}", how.len());
        for (head, at) in states {
            save(&dir, &vec![("main.dream".into(), main.into()), ("makes.dream".into(), makes(head, at)), ("uses.dream".into(), uses.into())]);
            let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, &cache, "program"));
            assert!(reused == clean, "{how:?} with {at} and {head}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            assert!(clean.code == Some(0), "{how:?} with {at} and {head}\n{}", clean.describe());
        }
    }
    remove(&dir);
}

#[test]
fn where_a_type_of_c_gets_its_memory_changes_as_in_a_clean_build() {
    let head = "@trusted\n\nuse std.intrinsics.{addr_of, int_to_ptr, ptr_to_int}\nuse std.memory.aligned\n\npub struct Held { pub at: ptr<Thing>?, pub n: usize }\n\n";
    let thing = "foreign \"c\" {\n    pub type Thing\n}\n\n";
    let own = "fn given(n: usize) -> ptr<Thing> needs Alloc { Alloc.alloc(8, 8).cast<Thing>() }\n\n";
    let named = |n: &str, body: &str| format!("pub fn give({n}: usize) -> Held needs Alloc {{ Held {{ at: {body}, n: {n} }} }}\n\n");
    let gives = |body: &str| named("n", body);
    let ways: Vec<String> = vec![
        format!("{thing}{}", gives("None")),
        format!("{thing}{}", gives("Some(Alloc.alloc(8, 8).cast<Thing>())")),
        format!("{thing}const PLACES: [u64; 8] = [1; 8]\n\n{}", gives("Some(addr_of(PLACES[n % 8]).cast<Thing>())")),
        format!("{thing}foreign \"c\" {{\n    fn given(n: usize) -> ptr<Thing>\n}}\n\n{}", gives("Some(given(n))")),
        format!("{thing}{own}{}", gives("Some(given(n))")),
        format!("{thing}{own}{}", gives("None")),
        format!("{thing}fn at(a: usize) -> usize {{ a }}\n\n{}", gives("Some(int_to_ptr<Thing>(at(ptr_to_int(Alloc.alloc(8, 8)))))")),
        format!("{thing}fn at(a: usize) -> usize {{ 4096 }}\n\n{}", gives("Some(int_to_ptr<Thing>(at(ptr_to_int(Alloc.alloc(8, 8)))))")),
        format!("{thing}fn seen_as<T>(p: ptr<usize>) -> ptr<T>? from p\n    requires aligned<T>(ptr_to_int(p))\n{{ Some(p.cast<T>()) }}\n\n{}", gives("seen_as<Thing>(Alloc.alloc(8, 8).cast<usize>())")),
        format!("{thing}fn seen_as<T>(p: ptr<usize>) -> ptr<T>? {{ None }}\n\n{}", gives("seen_as<Thing>(Alloc.alloc(8, 8).cast<usize>())")),
        format!("{thing}{}", named("many", "None")),
        format!("{thing}{}", named("many", "Some(Alloc.alloc(8, 8).cast<Thing>())")),
        format!("pub struct Thing {{ x: u64 }}\n\n{}", gives("Some(Alloc.alloc(8, 8).cast<Thing>())")),
    ];
    let main = "use std.alloc.{Arena, Heap}\nuse gives.{Held, give}\nuse keeps.keep\n\nfn far(n: usize) -> Held needs Alloc { give(n) }\n\nfn main() needs Out {\n    provide Alloc = Heap {}\n    let held = {\n        provide Alloc = Arena.new(4096)\n        far(3)\n    }\n    Out.println(\"{held.n}\")\n}\n";
    let keeps = "@trusted\n\nuse std.intrinsics.addr_of\nuse gives.Thing\n\npub struct Own { pub at: ptr<Thing> }\n\npub fn keep(of: view Thing) -> Own { Own { at: addr_of(of) } }\n";
    let from_one = |from: usize| {
        let dir = fresh(&format!("edits-where-from-{from}"));
        let mut told = vec![];
        for to in (0..ways.len()).flat_map(|to| [from, to]) {
            save(&dir, &vec![("main.dream".into(), main.into()), ("keeps.dream".into(), keeps.into()), ("gives.dream".into(), format!("{head}{}", ways[to]))]);
            let (clean, reused) = (build(&dir, &["check"], "--no-cache", "clean"), build(&dir, &["check"], "--cache=store", "program"));
            wait_until_nobody_writes(&dir.join("store"));
            assert!(reused == clean, "from {from} to {to}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            told.push(clean.describe());
        }
        remove(&dir);
        told.swap_remove(0)
    };
    let told: Vec<String> = std::thread::scope(|s| (0..ways.len()).map(|from| s.spawn(move || from_one(from))).collect::<Vec<_>>().into_iter().map(|t| t.join().unwrap()).collect());
    let is_ours: Vec<usize> = (0..ways.len()).filter(|i| told[*i].contains("E0504")).collect();
    assert_eq!(is_ours, [1, 4, 5, 6, 8, 11, 12], "{told:#?}");
}

#[test]
fn what_stands_only_with_a_function_comes_and_goes_with_it_as_in_a_clean_build() {
    let dir = fresh("edits-only-with");
    let program = |mark: &str, asks: &str, calls: &str| -> Sources {
        let walk = format!("{mark}pub fn asks() -> u32 {{ {asks} }}\npub fn between() -> u32 {{ asks() }}\n\n@only_with(asks)\npub fn answers(mut n: u32) {{ n = n * 2 % 100 + shown() }}\n\n@only_with(answers)\npub fn itself(mut n: u32) {{ n += 40 }}\n\n@only_with(shown)\npub fn with_answers(mut n: u32) {{ n = n % 100 + 500 }}\nfn shown() -> u32 {{ 7 }}\n");
        let main = format!("use walk.{{answers, asks, between, itself, with_answers}}\n\nfn main()\n    needs Out\n{{\n    var n = 1u32\n    {calls}\n    answers(mut n)\n    itself(mut n)\n    with_answers(mut n)\n    Out.println(\"{{n}}\")\n}}\n");
        vec![("main.dream".into(), main), ("walk.dream".into(), walk), ("dream.toml".into(), "[package]\nname = \"walk\"\nversion = \"1.0.0\"\n".into())]
    };
    let texts = [program("", "3", ""), program("", "3", "n += asks()"), program("", "3", "n += between()"), program("", "4", "n += between()"), program("", "4", "n += 2"), program("@small\n\n", "4", "n += 2"), program("@small\n\n", "4", "n += asks()")];
    let steps = [0, 1, 0, 2, 3, 4, 2, 0, 5, 6, 1, 5, 0];
    for how in &MODES[..2] {
        let cache = format!("--cache=store{}", how.len());
        let clean = texts.each_ref().map(|text| {
            save(&dir, text);
            build(&dir, how, "--no-cache", "clean")
        });
        assert!(clean[0] != clean[1] && clean.iter().all(|c| c.code == Some(0)), "{}", clean[0].describe());
        for step in steps {
            save(&dir, &texts[step]);
            let reused = build(&dir, how, &cache, "program");
            assert!(reused == clean[step], "{how:?} of {:?}\nincremental: {}\nclean: {}", texts[step], reused.describe(), clean[step].describe());
        }
    }
    remove(&dir);
}

#[test]
fn code_made_by_a_macro_inside_of_a_macro_names_the_place_where_it_is_written() {
    let dir = fresh("edits-made-twice");
    let macros = "macro inner(input: Tokens) -> Code {\n    quote { quote { let kept = 4\n        P { size: kept + LIMIT }.size } }\n}\n\nmacro outer(input: Tokens) -> Code { inner! {} }\nstruct P { size: u32 }\n";
    for text in [macros.to_string(), format!("{macros}\nfn main()\n    needs Out\n{{\n    Out.println(\"{{outer! {{ 1 }}}}\")\n}}\n")] {
        save(&dir, &vec![("main.dream".into(), text)]);
        let (clean, reused) = (build(&dir, MODES[2], "--no-cache", "clean"), build(&dir, MODES[2], "--cache=store", "program"));
        assert!(reused == clean, "incremental: {}\nclean: {}", reused.describe(), clean.describe());
        assert!(!clean.diagnostics.contains("LIMIT") || clean.diagnostics.contains("main.dream:3:26"), "{}", clean.describe());
    }
    remove(&dir);
}

#[test]
fn an_impl_that_an_attribute_replaces_is_read_as_a_whole_after_an_edit_below_it() {
    let dir = fresh("edits-replaced");
    let start = "macro noted(args: Tokens, item: Item) -> Item { item.without_attr(\"noted\") }\nstruct P { x: i64 }\n@noted\nimpl P {\n    fn one(self) -> i64 { self.x }\n    fn two(self) -> i64 { self.one() }\n}\nfn below(p: P) -> i64 { p.two() }\nfn main()\n    needs Out\n{\n    Out.println(\"{below(P { x: 1 })}\")\n}\n";
    for how in MODES {
        for (from, to) in [("", ""), ("p.two()", "p.three()"), ("p.two()", "p.one()"), ("p.two()", "(p.one()"), ("fn below", "@noted\nimpl P { fn four(self) {} }\nfn below"), ("x: 1", "x: 2 +")] {
            for text in [start.to_string(), start.replacen(from, to, 1)] {
                save(&dir, &vec![("main.dream".into(), text)]);
                let (reused, clean) = (build(&dir, how, "--cache=store", "program"), build(&dir, how, "--no-cache", "clean"));
                assert!(reused == clean, "{how:?} {to}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            }
        }
    }
    remove(&dir);
}

#[test]
fn a_type_of_std_without_its_arguments_is_told_alike_with_and_without_a_prepared_std() {
    let dir = fresh("edits-told-alike");
    ["std.new", "std32.new"].iter().for_each(|new| std::fs::create_dir_all(dir.join("of_all/dream").join(new)).unwrap());
    save(&dir, &vec![("main.dream".into(), "use std.map.Map\n\nstruct Own<T> { all: Vec<T> }\n\nimpl Own {}\n\nconst ALL: Vec = 1\n\nfn look(m: Map) {}\n\nfn main() {}\n".into())]);
    for how in MODES {
        let [with, without] = [&COMPILER, &WITHOUT_STD].map(|compiler| {
            let mut compiler = command(compiler, &dir, &[]);
            compiler.env("XDG_CACHE_HOME", dir.join("of_all")).env_remove("DREAM_WAITS_FOR_STD");
            build_with(compiler, &dir, how, "--no-cache", "program")
        });
        assert!(with == without, "{how:?}\nwith: {}\nwithout: {}", with.describe(), without.describe());
        assert!(with.diagnostics.matches("in an `impl` for all of them").count() == 1 && with.diagnostics.matches("error[E0216]").count() == 3, "{}", with.describe());
    }
}

#[test]
fn an_import_is_suggested_at_the_start_of_the_file_after_any_edit() {
    let dir = fresh("edits-import");
    let start = "struct P { x: i64 }\nfn turn(a: i64) -> i64 { a * 2 }\nfn step(p: P) -> i64 { p.x / 1 }\nfn main()\n    needs Out\n{\n    let p = P { x: 1 }\n    Out.println(\"{step(p)} {turn(3)}\")\n}\n";
    for how in MODES {
        for (text, wrong) in [(start.to_string(), false), (start.replace("p.x / 1", "p.x / 2").replace("    let p", "    give_way()\n    let p"), true)] {
            save(&dir, &vec![("main.dream".into(), text)]);
            let (reused, clean) = (build(&dir, how, "--cache=store", "program"), build(&dir, how, "--no-cache", "clean"));
            assert!(reused == clean, "{how:?}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            assert!(clean.diagnostics.contains("use std.thread.give_way\n") == wrong, "{}", clean.describe());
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

#[test]
fn a_bracket_that_closes_nothing_silences_the_end_of_the_file_after_any_edit() {
    let dir = fresh("edits-end");
    let (first, second, foreign) = ("fn first() {}\n\n", "fn second() {}\n\n", "foreign \"c\" {\n    fn f(a: i32)\n}\n\n");
    let (stray, unclosed) = ("    }\n", "fn third() {\n    (1\n}\n\n");
    let mut texts = vec![];
    for end in ["", "@inline\n", "@trusted\n", "use std.\n"] {
        for damage in ["", stray, unclosed] {
            texts.push(format!("{first}{damage}{second}{end}"));
            texts.push(format!("{first}{second}{damage}{end}"));
            texts.push(format!("use std.absent\n{foreign}{damage}{end}"));
        }
    }
    let count = texts.len();
    for start in 0..count {
        let to = [1, 3, 5, 9, 11, 12, 18, 27].map(|step| (start + step) % count);
        for text in to.into_iter().flat_map(|to| [start, to]) {
            save(&dir, &vec![("main.dream".into(), texts[text].clone())]);
            let (reused, clean) = (build(&dir, MODES[2], "--cache=store", "program"), build(&dir, MODES[2], "--no-cache", "clean"));
            assert!(reused == clean, "after {:?}\n{:?}\nincremental: {}\nclean: {}", texts[start], texts[text], reused.describe(), clean.describe());
        }
    }
    remove(&dir);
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
            let mut killed = command(&COMPILER, &dir, &args).stderr(Stdio::null()).spawn().unwrap();
            std::thread::sleep(Duration::from_micros(r.below(60_000) as u64));
            let _ = killed.kill();
            killed.wait().unwrap();
            let clean = build(&dir, how, "--no-cache", "clean");
            let reused = build(&dir, how, &cache, "program");
            assert!(reused == clean && clean.code == Some(0), "worker {worker}, step {step}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
        }
    });
    remove(&root);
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
                    let run = command(&COMPILER, dir, &args).output().unwrap();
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
    remove(&dir);
}

#[test]
fn builds_with_a_damaged_store_equal_clean_builds() {
    if on_wine::is_wine() {
        return told::skipped("under wine", "the store can't be written anew there");
    }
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
            wait_for_new_states(&dir);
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
            write_when_free(&store, &bytes);
        }
    });
    remove(&root);
}

#[test]
fn another_compiler_takes_nothing_from_the_store() {
    if on_wine::is_wine() {
        return told::skipped("under wine", "the store can't be written anew there");
    }
    let dir = fresh("edits-upgrade");
    save(&dir, &several_modules());
    let newer = dir.join("dream");
    assert!(Command::new("cp").arg(&*COMPILER).arg(&newer).status().unwrap().success());
    let checks = |compiler: &Path| {
        let run = command(compiler, &dir, &["check", "main.dream", "--cache=store", "--time"]).env("DREAM_WAITS_FOR_STD", "1").output().unwrap();
        let text = String::from_utf8(run.stderr).unwrap();
        assert!(run.status.success(), "{text}");
        text.lines().find(|l| l.starts_with("prove")).map_or(0, |line| line.split_whitespace().nth(3).unwrap().parse::<usize>().unwrap())
    };
    let old = &COMPILER;
    let all = checks(old);
    assert!(all > 20 && checks(old) == 0);
    assert_eq!(checks(&newer), all);
    assert_eq!(checks(&newer), 0);
    let clean = build(&dir, MODES[1], "--no-cache", "clean");
    assert!(build(&dir, MODES[1], "--cache=store", "program") == clean);
    assert!(build_with(command(&newer, &dir, &[]), &dir, MODES[1], "--cache=store", "program") == clean);
    remove(&dir);
}

#[test]
fn only_what_an_edit_touches_is_proven_again() {
    let dir = fresh("edits-proven");
    let unit = |i: usize, extra: &str| format!("struct S{i} {{ a: u32, b: u32 }}\nfn make_{i}(n: u32) -> S{i}\n    requires n < 100\n    ensures result.a == n\n{{\n    S{i} {{ a: n, b: n + {i}{extra} }}\n}}\nfn use_{i}() -> u32 {{ make_{i}(7).a + 1 }}\n");
    let checks = |edit: &dyn Fn(usize) -> String| {
        let text: String = (0..200).map(edit).collect();
        save(&dir, &vec![("main.dream".into(), text + "fn main() {}\n")]);
        let run = command(&COMPILER, &dir, &["check", "main.dream", "--cache=store", "--time"]).output().unwrap();
        let text = String::from_utf8(run.stderr).unwrap();
        assert!(run.status.success(), "{text}");
        text.lines().find(|l| l.starts_with("prove")).map_or(0, |line| line.split_whitespace().nth(3).unwrap().parse::<usize>().unwrap())
    };
    let all = checks(&|i| unit(i, ""));
    assert!(all > 500, "{all}");
    assert_eq!(checks(&|i| unit(i, "")), 0);
    assert_eq!(checks(&|i| format!("// moved\n{}", unit(i, ""))), 0);
    assert!(checks(&|i| unit(i, if i == 50 { " + 1" } else { "" })) < 10);
    assert!(checks(&|i| unit(i, "").replace("fn make_60(n: u32)", "fn make_60(n: u32, m: u32)").replace("make_60(7)", "make_60(7, 1)")) < 10);
    assert!(checks(&|i| if i == 70 { format!("fn new() {{}}\n{}", unit(i, "")) } else { unit(i, "") }) < 10);
    remove(&dir);
}

#[test]
fn a_proof_that_another_build_found_is_known_after_an_edit_too() {
    let dir = fresh("edits-found-elsewhere");
    let rows = "pub fn show(all: [u32], at: usize)\n    needs Out\n    requires at < all.len\n{\n    for i in 0..at + 1 {\n        Out.println(\"{all[i]} {all[at - i]} of {all.len}\")\n    }\n}\n";
    let main = |variants: &[&str]| {
        let arms: String = variants.iter().map(|v| format!("            {v} => out.write(\"{v}\")\n")).collect();
        format!("use rows\n\npub enum Trouble {{\n    {}\n}}\n\nimpl Display for Trouble {{\n    fn fmt(self, mut out: Fmt) {{\n        match self {{\n{arms}        }}\n    }}\n}}\n\nfn main()\n    needs Out\n{{\n    rows.show([3, 1, 2], 1)\n    Out.println(\"{{Trouble.Refused}}\")\n}}\n", variants.join("\n    "))
    };
    let checks = |how: &[&str], variants: &[&str]| {
        save(&dir, &vec![("main.dream".into(), main(variants)), ("rows.dream".into(), rows.into())]);
        let run = command(&COMPILER, &dir, &[how, &["main.dream", "--cache=store", "--time"]].concat()).output().unwrap();
        let text = String::from_utf8(run.stderr).unwrap();
        assert!(run.status.success(), "{text}");
        wait_for_new_states(&dir);
        text.lines().find(|l| l.starts_with("prove")).map_or(0, |line| line.split_whitespace().nth(3).unwrap().parse::<usize>().unwrap())
    };
    let build: &[&str] = &["build", "--debug", "-o", "program"];
    assert!(checks(&["check"], &["Refused"]) >= 4);
    assert_eq!(checks(build, &["Refused"]), 0);
    checks(&["check"], &["Refused", "Late"]);
    assert_eq!(checks(build, &["Refused", "Late"]), 0);
    remove(&dir);
}

#[test]
fn an_invariant_is_checked_again_when_a_function_it_calls_is_declared_differently() {
    let dir = fresh("edits-invariant");
    let program = |inside: bool, of: &str, gives: &str| -> Sources {
        let (function, call) = if inside { (format!("impl Total {{\n    pub fn sum_of({of}) -> {gives} {{ 0 }}\n}}\n"), "Total.sum_of") } else { (format!("pub fn sum_of({of}) -> {gives} {{ 0 }}\n"), "sum_of") };
        vec![("main.dream".into(), format!("struct Total {{\n    values: Vec<i64>\n    sum: i64\n\n    invariant self.sum == {call}(self.values)\n}}\n{function}fn main()\n    needs Alloc, Out\n{{\n    let t = Total {{ values: [], sum: 0 }}\n    Out.println(\"{{t.sum}}\")\n}}\n"))]
    };
    let right = ("values: [i64]", "i64");
    let wrong = [("values: [i64]", "i32"), ("values: [i64]", "i64 needs Out"), ("values: [i32]", "i64"), ("values: [i64], n: i64", "i64"), ("mut values: [i64]", "i64")];
    for inside in [false, true] {
        for how in [MODES[0], MODES[2]] {
            let cache = format!("--cache=store{inside}{}", how.len());
            for (of, gives) in wrong.into_iter().flat_map(|w| [right, w]).chain([right]) {
                save(&dir, &program(inside, of, gives));
                let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, &cache, "program"));
                assert!(reused == clean, "{how:?} of ({of}) -> {gives}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
                assert_eq!(clean.code, Some(((of, gives) != right) as i32), "{how:?} of ({of}) -> {gives}\n{}", clean.describe());
                wait_for_new_states(&dir);
            }
        }
    }
    remove(&dir);
}

#[test]
fn what_goes_into_a_buffer_follows_its_invariant() {
    let dir = fresh("edits-wordwise");
    let text = "use std.mem.Wordwise\n\nconst FIRST: u32 = 0\nconst MOST: u32 = 256\n\nstruct Place {\n    at: u32\n    invariant at < MOST && at >= FIRST\n}\n\nfn bytes_of<T: Wordwise>(items: [T]) -> usize { items.as_bytes().len }\n\nfn main()\n    needs Out\n{\n    Out.println(\"{bytes_of([Place { at: 9 }; 3])}\")\n}\n";
    let steps = [("FIRST: u32 = 0", "FIRST: u32 = 1", false), ("FIRST: u32 = 1", "FIRST: u32 = 0", true), ("at < MOST &&", "at + 1 < MOST &&", true), ("MOST: u32 = 256", "MOST: u32 = 1", false), ("MOST: u32 = 1", "MOST: u32 = 100", true), (" && at >= FIRST", " && at > FIRST", false), (" && at > FIRST", "", true), ("at: u32\n", "at: u32\n    more: u32 = 0\n", false)];
    for how in [MODES[0], MODES[2]] {
        let (mut now, cache) = (text.to_owned(), format!("--cache=store{}", how.len()));
        for (from, to, fits) in [("", "", true)].into_iter().chain(steps) {
            now = now.replace(from, to);
            save(&dir, &vec![("main.dream".into(), now.clone())]);
            let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, &cache, "program"));
            assert!(reused == clean, "{how:?} of {now}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            assert_eq!(clean.code, Some(!fits as i32), "{how:?} of {now}\n{}", clean.describe());
            wait_for_new_states(&dir);
        }
    }
    remove(&dir);
}

#[test]
fn nothing_is_proven_that_rests_on_a_damaged_function() {
    let law = "law sealed {\n    any n: u32\n    open(seal(n)) == n\n}\n";
    let check = "fn sealed(n: u32) {\n    assert open(seal(n)) == n\n}\n";
    par_for(2, 1, |i| proven_only_while_all_is_whole(["law", "check"][i], [law, check][i], ["E0704", "E07"][i]));
}

fn proven_only_while_all_is_whole(name: &str, claim: &str, refused: &str) {
    let dir = fresh(&format!("edits-damaged-{name}"));
    let text = |key: &str, seal: &str| format!("ghost fn key() -> u32 {{\n    {key}\n}}\nghost fn seal(n: u32) -> u32 {{\n    {seal}\n}}\nghost fn open(n: u32) -> u32 {{ n ^ key() }}\n\n{claim}\nfn main() {{}}\n");
    let whole = text("77", "n ^ key()");
    let steps = [
        (whole.clone(), true, ""),
        (text("77", "n ^ kez()"), false, "E0111"),
        (text("77", "n ^ 77 +"), false, "E00"),
        (text("seventy", "n ^ key()"), false, "E0111"),
        (text("78", "n ^ 77"), true, refused),
        (text("78", "n ^ missing"), false, "E0111"),
        (text("78", "n ^ 78"), true, ""),
    ];
    for (text, is_tried, code) in steps {
        wait_for_new_states(&dir);
        save(&dir, &vec![("main.dream".into(), text.clone())]);
        for cache in ["--no-cache", "--cache=store"] {
            let run = command(&COMPILER, &dir, &["check", "main.dream", cache, "--time"]).output().unwrap();
            let told = String::from_utf8(run.stderr).unwrap();
            let checks = told.lines().find(|l| l.starts_with("prove")).map_or(0, |line| line.split_whitespace().nth(3).unwrap().parse::<usize>().unwrap());
            let was_seen_before = cache != "--no-cache" && !code.is_empty() && checks == 0;
            assert!((checks > 0) == is_tried || was_seen_before, "{checks} checks, {cache}\n{text}\n{told}");
            let errors = told.matches("error[E").count();
            assert!(run.status.success() == code.is_empty() && errors == usize::from(!code.is_empty()) && told.contains(code), "{cache}\n{text}\n{told}");
        }
    }
    remove(&dir);
}

#[test]
fn a_mistake_that_is_hidden_behind_another_stops_no_compiler() {
    let dir = fresh("edits-hidden-mistake");
    let field = "    run: move fn(str) -> i64 needs Out\n";
    let whole = format!("struct Command {{\n    name: str\n{field}}}\nfn hello(who: str) -> i64 needs Out {{ 0 }}\nfn greeter(move text: String) -> move fn(str) -> i64 needs Out\n    needs Alloc\n{{\n    move |who| text.len as i64\n}}\nconst COMMANDS: [Command; 3] = [\n    Command {{ name: \"hello\", run: hello }},\n    Command {{ name: \"bye\", run: hello }},\n    Command {{ name: \"greet\", run: greeter(\"good day\".to_string()) }}\n]\nfn run(name: str) -> Option<i64> {{ None }}\nfn main() needs Out {{ Out.println(\"{{COMMANDS.len}} {{run(COMMANDS[0].name) == None}}\") }}\n");
    let twice = whole.replace(field, &field.repeat(2));
    let hidden = twice.replace("Option<i64>", "Option>i64>");
    for how in [MODES[0], MODES[2]] {
        for (step, (text, code)) in [(&hidden, "E0010"), (&whole, ""), (&hidden, "E0010"), (&twice, "E01")].into_iter().enumerate() {
            save(&dir, &vec![("main.dream".into(), text.clone())]);
            let cache = format!("--cache=store{}", how.len());
            for cache in ["--no-cache", &cache] {
                let run = command(&COMPILER, &dir, how).args(["main.dream", cache, "-o", "program"].iter().take(if how == MODES[2] { 2 } else { 4 })).env("DREAM_SHOW_EVERY_CRASH", "1").env("DREAM_COMPARES_ANSWERS", "1").output().unwrap();
                let told = String::from_utf8(run.stderr).unwrap();
                assert!(run.status.code() == Some(!code.is_empty() as i32) && told.contains(code), "{how:?}, step {step}, {cache}\n{text}\n{told}");
            }
            wait_for_new_states(&dir);
        }
    }
    remove(&dir);
}

#[test]
fn a_file_that_is_saved_without_a_change_gives_the_same_warnings() {
    let dir = fresh("edits-saved-again");
    let sources = vec![("main.dream".into(), "fn first<U>(move a: Iter<U>, move b: Iter<U>) -> Iter<U> from (a, b) {\n    for x in a { yield x }\n}\n\nfn main() needs Out {\n    provide Alloc = Heap {}\n    let l = [\"ab\", \"abc\"]\n    for t in first(l.iter(), l.iter().map(|n| \"{n}!\")) { Out.print(\"[{t}]\") }\n    let kept = l[0].clone_it()\n    Out.println(kept)\n}\n\nimpl str {\n    @noinline\n    fn clone_it(self) -> str needs Alloc { \"{self}?\" }\n}\n".to_owned())];
    for how in MODES {
        save(&dir, &sources);
        let clean = build(&dir, how, "--no-cache", "clean");
        assert!(clean.code == Some(0) && clean.diagnostics.matches("W0526").count() == 1, "{how:?}: {}", clean.describe());
        for again in 0..3 {
            let reused = build(&dir, how, "--cache=store", "program");
            assert!(reused == clean && reused.quick == (again > 0), "{how:?}, build {again}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            wait_for_new_states(&dir);
            save_again(&dir, &sources);
        }
    }
    remove(&dir);
}

#[test]
fn a_long_function_is_told_about_as_in_a_clean_build_after_each_edit() {
    let dir = fresh("edits-long");
    let source = |edited: &str| {
        let steps: String = (0..400).map(|i| format!("    x = x *% {} +% (x >> {})\n", 2 * i + 3, i % 7 + 1)).collect();
        format!("fn least(n: u32) -> u32\n    requires n > 0\n{{\n    n - 1\n}}\n\nfn eats(move s: String) -> usize {{\n    s.len\n}}\n\nfn main()\n    needs Out, Alloc\n{{\n    var x = 5u32\n    let s = \"a text\".to_string()\n{steps}{edited}    Out.println(\"{{x}} {{s}}\")\n}}\n")
    };
    let lost = "    let n = eats(move s)\n    x = x +% n as u32\n";
    let unproven = "    x = least(x >> 31 >> 1)\n";
    let edits = ["", "    x = x +% 1\n", lost, unproven, "    x = least(x | 1)\n", &[lost, unproven].concat(), "    var spare = 1\n", unproven, "", "    x = 1 +\n", "    x = least(3)\n"];
    let mut refused = 0;
    for (i, edited) in edits.iter().enumerate() {
        save(&dir, &vec![("main.dream".into(), source(edited))]);
        wait_for_new_states(&dir);
        let now = build(&dir, &["build", "--debug"], "--cache=store", "program");
        let clean = build(&dir, &["build", "--debug"], "--no-cache", "clean");
        assert_eq!((now.code, &now.diagnostics, now.program == clean.program), (clean.code, &clean.diagnostics, true), "{i}: {edited}");
        assert!(!now.diagnostics.contains("internal"), "{}", now.diagnostics);
        refused += u32::from(now.code != Some(0));
    }
    assert_eq!(refused, 5);
    remove(&dir);
}

#[test]
fn warnings_are_repeated_and_a_failed_build_keeps_the_proofs_that_held() {
    let dir = fresh("edits-kept");
    let source = |last: &str| (0..20).map(|i| format!("fn held_{i}(n: u32) -> u32\n    requires n < 9\n    ensures result == n + {i}\n{{\n    n + {i}\n}}\n")).collect::<String>() + "fn all() {\n" + &(0..20).map(|i| format!("    held_{i}(1)\n")).collect::<String>() + "}\n" + last + "fn main() {\n    var unused = 1\n    all()\n" + if last.is_empty() { "}\n" } else { "    wrong()\n}\n" };
    let run = |last: &str| {
        save(&dir, &vec![("main.dream".into(), source(last))]);
        std::thread::sleep(Duration::from_millis(40));
        let run = command(&COMPILER, &dir, &["build", "main.dream", "--cache=store", "--time", "-o", "program"]).output().unwrap();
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
    remove(&dir);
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
fn small_edits_take_over_the_last_check_and_equal_clean_checks() {
    small_edits("edits-small-check", MODES[2]);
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
    remove(&root);
}

const WITH_SERVICES: &str = "service Log {
    fn warn(n: u32)
}

struct Loud { by: u32 }

impl Log for Loud {
    fn warn(self, n: u32)
        needs Out
    {
        Out.println(\"{n +% self.by}\")
    }
}

fn work()
    needs Log, Io, Out
{
    let warn = || Log.warn(2)
    Io.scope(|mut all| {
        all.spawn(|| Out.println(\"first\"))
        all.spawn(|| warn())
    })
    let _ = Io.both(|| Log.warn(3), || Log.warn(4))
}

fn main()
    needs Io, Out
{
    provide Log = Loud { by: 3 }
    work()
}
";

#[test]
fn work_after_an_edit_does_not_look_at_code_that_is_gone() {
    let root = fresh("edits-gone");
    let edits = [
        (WITH_SERVICES, "services in another order", "needs Log, Io, Out", "needs Out, Io, Log"),
        (WITH_SERVICES, "a service twice", "needs Log, Io, Out", "needs Log, Io, Out, Log"),
        (WITH_SERVICES, "closures less", "    let _ = Io.both(|| Log.warn(3), || Log.warn(4))\n", ""),
        (WITH_SERVICES, "a closure in front of others", "    let warn = || Log.warn(2)\n", "    let more = || Log.warn(1)\n    more()\n    let warn = || Log.warn(2)\n"),
        (WITH_SERVICES, "a handler that is written anew", "    {\n        Out.println(\"{n +% self.by}\")", "    // moved\n    {\n        Out.println(\"{n}\")"),
        (WITH_SERVICES, "a function with another name", "work()", "labour()"),
        (BEHIND_A_TRAIT, "a method of a value behind a trait", "-> T { f", "-> T\n        requires 1 < 2\n    { f"),
    ];
    par_for(edits.len() * ITEM_MODES.len(), 1, |i| {
        let (source, what, before, after) = edits[i / ITEM_MODES.len()];
        let how = ITEM_MODES[i % ITEM_MODES.len()];
        let dir = root.join(i.to_string());
        std::fs::create_dir_all(&dir).unwrap();
        assert!(source.contains(before), "{what}");
        let edited = source.replace(before, after);
        for (step, text) in [source, &edited, source, &edited].into_iter().enumerate() {
            save(&dir, &vec![("main.dream".into(), text.to_owned())]);
            let mut compiler = command(&COMPILER, &dir, &[]);
            compiler.env("DREAM_SHOW_EVERY_CRASH", "1").env("DREAM_COMPARES_ANSWERS", "1");
            let reused = build_with(compiler, &dir, how, "--cache=store", "program");
            let clean = build(&dir, how, "--no-cache", "clean");
            assert!(reused == clean && clean.code == Some(0), "{what}, {how:?}, step {step}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
        }
    });
    remove(&root);
}

const BEHIND_A_TRAIT: &str = "trait Step {
    fn base(self) -> i64
    fn map<T>(self, f: fn(i64) -> T) -> T { f(self.base()) }
}
struct A { n: i64 }
impl Step for A { fn base(self) -> i64 { self.n } }

fn main()
    needs Alloc, Out
{
    let steps: Vec<any Step> = [A { n: 3 }]
    for s in steps { Out.println(\"{s.map(|x| x + 1)}\") }
}
";

const ITEM_EDITS: [(&str, bool, &str, &str, &str); 17] = [
    ("a new function", true, "fn main()", "", "fn added(n: u32) -> u32 { n + 1 }\n\n"),
    ("a new type with derived code", true, "struct Pair", "", "@derive(Eq, Display)\nstruct Added { a: u8 }\n\n"),
    ("a new constant that hides nothing", true, "fn main()", "", "const ADDED: u32 = 7\n\n"),
    ("a new import", true, "enum Fault", "", "use std.math\n"),
    ("an implementation", true, "impl More for Pair {\n    fn more(self) -> i64 { self.a *% 2 }\n}\n", "", "@"),
    ("a method", true, "    fn sum(self) -> i64 { self.a +% self.b }\n", "", "@"),
    ("a function that is used", true, "fn scale(x: i64) -> i64 {\n    x *% 3\n}\n", "", "@"),
    ("the end of a function with a promise", true, "    n + 1\n}\n\nfn caller", "    n + (1\n}\n\nfn caller", "@"),
    ("a brace that is never closed", false, "    bounded(7)", "    { bounded(7)", "@"),
    ("an import that a macro shares with the file", false, "use html.{Html, html}\n", "", "@"),
    ("a type whose derived code is used by another", true, "@derive(Display)\nstruct Metres { value: f64 }\n\n", "", "@"),
    ("a test", true, "test \"first\" { assert scale(1) == 3 }\n", "", "@"),
    ("the name of a test", true, "\"first\"", "\"second\"", "@"),
    ("the name of a type", true, "struct Metres", "struct Yards", "@"),
    ("a trait of a type of std, whose user names only the method", true, "impl Twice for Vec<u8> {}\n", "", "@"),
    ("an error in the header of a function that an attribute replaces", true, "fn weigh(n: u32) -> u32", "fn weigh(n: u32) ->= u32", "@"),
    ("a function that an attribute replaces", true, "@weighed\nfn weigh(n: u32) -> u32 { n }\n", "", "@"),
];

const ITEMS: &str = "use html.{Html, html}
enum Fault { None, Far(Place), Bad(Metres) }

@derive(Display)
struct Metres { value: f64 }

@derive(Display)
@display(\"at {line + 1}: {column}\")
struct Place { line: u32, column: u32 }

struct Pair { a: i64, b: i64 }

trait More { fn more(self) -> i64 }

impl Pair {
    fn sum(self) -> i64 { self.a +% self.b }
}

impl More for Pair {
    fn more(self) -> i64 { self.a *% 2 }
}

trait Twice { fn twice(self) -> u32 { 2 } }
impl Twice for Vec<u8> {}
fn doubled(xs: Vec<u8>) -> u32 { xs.twice() }

macro weighed(args: Tokens, item: Item) -> Item {
    let made = Code.ident(\"Weight\")
    item.beside(quote { struct $made { grams: u32 } })
}

fn scale(x: i64) -> i64 {
    x *% 3
}

@weighed
fn weigh(n: u32) -> u32 { n }

fn weight() -> u32 { Weight { grams: 1 }.grams }

test \"first\" { assert scale(1) == 3 }

fn bounded(n: u32) -> u32
    requires n < 100
    ensures result == n + 1
{
    n + 1
}

fn caller() -> u32
    ensures result == 8
{
    bounded(7)
}

fn page(name: str) -> Html
    needs Alloc
{
    html! { <b>{name}</b> }
}

fn main()
    needs Out, Alloc
{
    let p = Pair { a: scale(4), b: 5 }
    let name = \"x\"
    Out.println(\"{p.sum()} {p.more()} {caller()} {Place { line: 1, column: 2 }}\")
    Out.println(\"{Metres { value: 2.5 }} {page(name)}\")
}
";

#[test]
fn edits_of_items_take_over_the_last_build_and_equal_clean_builds() {
    let root = fresh("edits-items-small");
    save(&root, &vec![("main.dream".into(), "fn main() {}\n".into())]);
    build(&root, MODES[1], "--no-cache", "none");
    par_for(ITEM_EDITS.len() * ITEM_MODES.len(), 1, |i| {
        let ((what, is_quick, before, after, add), how) = (ITEM_EDITS[i / ITEM_MODES.len()], ITEM_MODES[i % ITEM_MODES.len()]);
        let dir = root.join(i.to_string());
        std::fs::create_dir_all(&dir).unwrap();
        assert!(ITEMS.contains(before), "{what}");
        let edited = if add == "@" { ITEMS.replacen(before, after, 1) } else { ITEMS.replacen(before, &format!("{add}{before}"), 1) };
        for (order, texts) in [[ITEMS, &edited, ITEMS], [&edited, ITEMS, &edited]].into_iter().enumerate() {
            for (step, text) in texts.into_iter().enumerate() {
                save(&dir, &vec![("main.dream".into(), text.to_owned()), ("dream.toml".into(), "[dependencies]\nhtml = \"0.1.0\"\n".into())]);
                let clean = build(&dir, how, "--no-cache", "clean");
                assert!(text != ITEMS || clean.code == Some(0), "{what}: {}", clean.describe());
                let reused = build(&dir, how, "--cache=store", "program");
                assert!(reused == clean, "{what}, {how:?}, step {step} of {order}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
                assert!(reused.quick || step == 0 || !is_quick, "{what}, {how:?}, step {step} of {order}: everything was compiled again");
            }
            remove(&dir.join("store"));
        }
    });
    remove(&root);
}

const FOUND_BY_FUZZING: [(&str, &str, &str); 76] = [(
    "an `impl` goes with a function that a macro makes inside of one of its methods",
    "use std.macros.{Item, Tokens}\n\nmacro loud(args: Tokens, item: Item) -> Item {\n    let body = item.body.unwrap()\n    item.with_body(quote { $body.to_upper() })\n}\n\nmacro holds(args: Tokens, item: Item) -> Item {\n        fn within() -> String needs Alloc { \"within\" }\n        \"{first} {$body}\"\n    })\n}\n\nstruct Door { a: u32 }\n\nimpl Door {\n    fn text(self) -> String needs Alloc {\n        @loud\n        fn inner() -> String needs Alloc { \"door\" }\n    }\n}",
    "use std.cpu.has_newer_cpu_for\n\nstruct Table { rows: [u32; 100] }\n\nimpl Table {\n    @newer_cpu\n    fn largest_newer(self) -> u32 { self.largest_plain() }\n\n    @inline\n    fn largest_plain(self) -> u32 {\n        var most = 0u32\n        for r in self.rows { most = max(most, r) }\n        most\n    }\n\n    fn largest(self) -> u32 { if has_newer_cpu_for(self.rows.len * 4) { self.largest_newer() } else { self.largest_plain() } }\n}",
), (
    "a function that a test with parameters calls comes",
    "fn odd(n: u32) -> bool { n % 2 == 1 }\n\ntest \"of the table\"(n: u32) {\n    assert(even(n) != odd(n))\n}\n\nfn main() {}\n",
    "fn even(n: u32) -> bool { n % 2 == 0 }\n\nfn odd(n: u32) -> bool { n % 2 == 1 }\n\ntest \"of the table\"(n: u32) {\n    assert(even(n) != odd(n))\n}\n\nfn main() {}\n",
), (
    "a function that a test with parameters calls goes",
    "fn even(n: u32) -> bool { n % 2 == 0 }\n\nfn odd(n: u32) -> bool { n % 2 == 1 }\n\ntest \"of the table\"(n: u32) {\n    assert(even(n) != odd(n))\n}\n\nfn main() {}\n",
    "fn odd(n: u32) -> bool { n % 2 == 1 }\n\ntest \"of the table\"(n: u32) {\n    assert(even(n) != odd(n))\n}\n\nfn main() {}\n",
), (
    "a function that a test with parameters calls comes with another one",
    "fn odd(n: u32) -> bool { n % 2 == 1 }\n\ntest \"of the table\"(n: u32) {\n    assert(even(n) != odd(n))\n}\n\nfn main() {}\n",
    "fn even(n: u32) -> bool { n % 2 == 0 }\n\nfn odd(n: u32) -> bool { n % 2 == 1 }\n\ntest \"of the table\"(n: u32) {\n    assert(even(n) != odd(n))\n}\n\nfn more() -> u32 { 4 }\n\nfn main() {}\n",
), (
    "a macro, what it is called for and the function that its code names go in one edit",
    "use std.macros.{Item, Tokens}\n\nmacro calls(args: Tokens, item: Item) -> Item { item.with_body(quote { far() }) }\n\nfn far() -> u32 { 4 }\n\n@calls\nfn other() -> u32 { 3 }\n\nfn main() needs Out { Out.println(\"{other()}\") }\n",
    "fn main() {}\n",
), (
    "a macro, its call and the function that its code names go in one edit",
    "use std.macros.{Item, Tokens}\n\nmacro calls(args: Tokens, item: Item) -> Item { item.with_body(quote { far() }) }\n\nfn far() -> u32 { 4 }\n\n@calls\nfn other() -> u32 { 3 }\n\nfn main() needs Out { Out.println(\"{other()}\") }\n",
    "fn other() -> u32 { 3 }\n\nfn main() needs Out { Out.println(\"{other()}\") }\n",
), (
    "a macro, its call and the function that its code names come in one edit",
    "fn main() {}\n",
    "use std.macros.{Item, Tokens}\n\nmacro calls(args: Tokens, item: Item) -> Item { item.with_body(quote { far() }) }\n\nfn far() -> u32 { 4 }\n\n@calls\nfn other() -> u32 { 3 }\n\nfn main() needs Out { Out.println(\"{other()}\") }\n",
), (
    "a function comes into a file in which a macro makes a function inside of a body",
    "use std.macros.{Item, Tokens}\n\nmacro loud(args: Tokens, item: Item) -> Item {\n    let body = item.body.unwrap()\n    item.with_body(quote { $body.to_upper() })\n}\n\nfn other(a: u32) -> u32 { a +% 1 }\n\nfn main()\n    needs Out, Alloc\n{\n    @loud\n    fn inner() -> String needs Alloc { \"inner\" }\n    Out.println(\"{inner()} {other(2)}\")\n}\n",
    "use std.macros.{Item, Tokens}\n\nmacro loud(args: Tokens, item: Item) -> Item {\n    let body = item.body.unwrap()\n    item.with_body(quote { $body.to_upper() })\n}\n\nfn other(a: u32) -> u32 { a +% 1 }\n\nfn main()\n    needs Out, Alloc\n{\n    @loud\n    fn inner() -> String needs Alloc { \"inner\" }\n    Out.println(\"{inner()} {other(2)}\")\n}\n\nfn more() -> u32 { 3 }\n",
), (
    "a function that a macro makes inside of a body beside one that it makes in the file changes its text",
    "use std.macros.{Item, Tokens}\n\nmacro loud(args: Tokens, item: Item) -> Item {\n    let body = item.body.unwrap()\n    item.with_body(quote { $body.to_upper() })\n}\n\n@loud\nfn outside() -> String needs Alloc { \"outside\" }\n\nfn other(a: u32) -> u32 { a +% 1 }\n\nfn main()\n    needs Out, Alloc\n{\n    @loud\n    fn inner() -> String needs Alloc { \"inner\" }\n    Out.println(\"{inner()} {outside()} {other(2)}\")\n}\n",
    "use std.macros.{Item, Tokens}\n\nmacro loud(args: Tokens, item: Item) -> Item {\n    let body = item.body.unwrap()\n    item.with_body(quote { $body.to_upper() })\n}\n\n@loud\nfn outside() -> String needs Alloc { \"outside\" }\n\nfn other(a: u32) -> u32 { a +% 1 }\n\nfn main()\n    needs Out, Alloc\n{\n    @loud\n    fn inner() -> String needs Alloc { \"innen\" }\n    Out.println(\"{inner()} {outside()} {other(2)}\")\n}\n\nfn more() -> u32 { 3 }\n",
), (
    "a method comes beside one that holds a function a macro makes",
    "use std.macros.{Item, Tokens}\n\nmacro loud(args: Tokens, item: Item) -> Item {\n    let body = item.body.unwrap()\n    item.with_body(quote { $body.to_upper() })\n}\n\nmacro holds(args: Tokens, item: Item) -> Item {\n    let body = item.body.unwrap()\n    item.with_body(quote {\n        fn within() -> String needs Alloc { \"within\" }\n        let first = within()\n        \"{first} {$body}\"\n    })\n}\n\nstruct Door { a: u32 }\n\nimpl Door {\n    fn text(self) -> String needs Alloc {\n        @loud\n        fn inner() -> String needs Alloc { \"door\" }\n        inner()\n    }\n}\n\n@holds\nfn other() -> String needs Alloc { \"other\" }\n\nfn main()\n    needs Out, Alloc\n{\n    let d = Door { a: 1 }\n    Out.println(\"{d.text()} {other()}\")\n}\n",
    "use std.macros.{Item, Tokens}\n\nmacro loud(args: Tokens, item: Item) -> Item {\n    let body = item.body.unwrap()\n    item.with_body(quote { $body.to_upper() })\n}\n\nmacro holds(args: Tokens, item: Item) -> Item {\n    let body = item.body.unwrap()\n    item.with_body(quote {\n        fn within() -> String needs Alloc { \"within\" }\n        let first = within()\n        \"{first} {$body}\"\n    })\n}\n\nstruct Door { a: u32 }\n\nimpl Door {\n    fn more(self) -> u32 { self.a }\n\n    fn text(self) -> String needs Alloc {\n        @loud\n        fn inner() -> String needs Alloc { \"door\" }\n        inner()\n    }\n}\n\n@holds\nfn other() -> String needs Alloc { \"other\" }\n\nfn main()\n    needs Out, Alloc\n{\n    let d = Door { a: 1 }\n    Out.println(\"{d.text()} {other()}\")\n}\n",
), (
    "a function gets the name of one that a macro makes inside of bodies",
    "use std.macros.{Item, Tokens}\n\nmacro loud(args: Tokens, item: Item) -> Item {\n    let body = item.body.unwrap()\n    item.with_body(quote { $body.to_upper() })\n}\n\nmacro holds(args: Tokens, item: Item) -> Item {\n    let body = item.body.unwrap()\n    item.with_body(quote {\n        fn within() -> String needs Alloc { \"within\" }\n        let first = within()\n        \"{first} {$body}\"\n    })\n}\n\nstruct Door { a: u32 }\n\nimpl Door {\n    fn text(self) -> String needs Alloc {\n        @loud\n        fn inner() -> String needs Alloc { \"door\" }\n        inner()\n    }\n}\n\n@holds\nfn other() -> String needs Alloc { \"other\" }\n\nfn main()\n    needs Out, Alloc\n{\n    let d = Door { a: 1 }\n    Out.println(\"{d.text()} {other()}\")\n}\n",
    "use std.macros.{Item, Tokens}\n\nmacro loud(args: Tokens, item: Item) -> Item {\n    let body = item.body.unwrap()\n    item.with_body(quote { $body.to_upper() })\n}\n\nmacro holds(args: Tokens, item: Item) -> Item {\n    let body = item.body.unwrap()\n    item.with_body(quote {\n        fn within() -> String needs Alloc { \"within\" }\n        let first = within()\n        \"{first} {$body}\"\n    })\n}\n\nstruct Door { a: u32 }\n\nimpl Door {\n    fn text(self) -> String needs Alloc {\n        @loud\n        fn inner() -> String needs Alloc { \"door\" }\n        inner()\n    }\n}\n\n@holds\nfn other() -> String needs Alloc { \"other\" }\n\nfn main()\n    needs Out, Alloc\n{\n    let d = Door { a: 1 }\n    Out.println(\"{d.text()} {other()}\")\n}\n\nfn inner() -> u32 { 3 }\n\nfn within() -> u32 { 4 }\n",
), (
    "code that reads some lanes past an array is taken over from the last build",
    "use std.cpu.has_newer_cpu_for\n\nstruct Table { rows: [u32; 100] }\n\nimpl Table {\n    @newer_cpu\n    fn largest_newer(self) -> u32 { self.largest_plain() }\n\n    @inline\n    fn largest_plain(self) -> u32 {\n        var most = 0u32\n        for r in self.rows { most = max(most, r) }\n        most\n    }\n\n    fn largest(self) -> u32 { if has_newer_cpu_for(self.rows.len * 4) { self.largest_newer() } else { self.largest_plain() } }\n}\n\n@noinline\nfn shown(n: u32) -> u32 { n / 3 }\n\nfn main()\n    needs Out\n{\n    var t = Table { rows: [0; 100] }\n    for i in 0..100 { t.rows[i] = (i as u32 *% 2_654_435_761) >> 7 }\n    Out.println(\"{shown(t.largest())}\")\n}\n",
    "use std.cpu.has_newer_cpu_for\n\nstruct Table { rows: [u32; 100] }\n\nimpl Table {\n    @newer_cpu\n    fn largest_newer(self) -> u32 { self.largest_plain() }\n\n    @inline\n    fn largest_plain(self) -> u32 {\n        var most = 0u32\n        for r in self.rows { most = max(most, r) }\n        most\n    }\n\n    fn largest(self) -> u32 { if has_newer_cpu_for(self.rows.len * 4) { self.largest_newer() } else { self.largest_plain() } }\n}\n\n@noinline\nfn shown(n: u32) -> u32 { n / 5 }\n\nfn main()\n    needs Out\n{\n    var t = Table { rows: [0; 100] }\n    for i in 0..100 { t.rows[i] = (i as u32 *% 2_654_435_761) >> 7 }\n    Out.println(\"{shown(t.largest())}\")\n}\n",
), (
    "a method changes beside one whose macro lists the module, and the module gets another item",
    "use std.macros.{Code, Module, Tokens}\n\nmacro all(input: Tokens) -> Code {\n    var names: String = \"\"\n    for i in Module.here().items() { names.push_str(\"{i.name} \") }\n    Code.str(names)\n}\n\nstruct Door { width: u32 }\nimpl Door {\n    fn wide(self) -> u32 { self.width +% 3 }\n    fn others(self) -> str { all! {} }\n}\n\nfn main()\n    needs Out\n{\n    let door = Door { width: 1 }\n    Out.println(\"{door.wide()} {door.others()}\")\n}\n",
    "use std.macros.{Code, Module, Tokens}\n\nmacro all(input: Tokens) -> Code {\n    var names: String = \"\"\n    for i in Module.here().items() { names.push_str(\"{i.name} \") }\n    Code.str(names)\n}\n\nstruct Window { width: u32 }\nstruct Door { width: u32 }\nimpl Door {\n    fn wide(self) -> u32 { self.width +% 4 }\n    fn others(self) -> str { all! {} }\n}\n\nfn main()\n    needs Out\n{\n    let door = Door { width: 1 }\n    Out.println(\"{door.wide()} {door.others()}\")\n}\n",
), (
    "a function calls one from now on that nobody had asked about and that leads back to it",
    "fn c1(x: usize) -> usize { k(x) }\n\nfn k(x: usize) -> usize { x }\n\nfn u(x: usize) -> usize { c1(x) }\n\nfn p(x: usize) -> usize\n    ensures result == c1(x)\n{\n    c1(x)\n}\n\nfn q(x: usize) -> usize\n    ensures result == c1(3)\n{\n    3\n}\n\nfn main()\n    needs Out\n{\n    Out.println(\"{p(2)} {q(3)} {u(1)}\")\n}\n",
    "fn c1(x: usize) -> usize { k(x) }\n\nfn k(x: usize) -> usize { if x > 5 { u(x - 1) } else { x } }\n\nfn u(x: usize) -> usize { c1(x) }\n\nfn p(x: usize) -> usize\n    ensures result == c1(x)\n{\n    c1(x)\n}\n\nfn q(x: usize) -> usize\n    ensures result == c1(3)\n{\n    3\n}\n\nfn main()\n    needs Out\n{\n    Out.println(\"{p(2)} {q(3)} {u(1)}\")\n}\n",
), (
    "a generator that runs only while compiling keeps more from now on",
    "// 317\nfn first_of(x: i64) -> usize\n    needs Alloc\n{\n    let v: Vec<i64> = [x]\n    v.len\n}\n\nfn twice(x: i64) -> Iter<i64>\n    needs Alloc\n{\n    let v: Vec<i64> = [x, x]\n    yield v[0]\n    yield v[1]\n}\n\nfn apply(f: fn(i64) -> usize) -> usize { f(2) }\n\nconst LENGTHS: usize = [1i64, 2]\n    .iter()\n    .map(|x| {\n        let v: Vec<i64> = [x, x]\n        v.len\n    })\n    .sum()\n\nconst APPLIED: usize = apply(|x| {\n    let v: Vec<i64> = [x]\n    v.len\n})\n\nconst NAMED: usize = apply(first_of)\nconst DOUBLED: i64 = twice(3).map(|x| x + (twice(x).max() else { 0 })).sum()\nconst SKIPPED: Option<i64> = (0..3i64).iter().skip_while(|x| [x] == [0]).min()\n\nfn inside() -> usize\n    needs Alloc\n{\n    comptime [1i64, 2, 3]\n        .iter()\n        .map(|x| {\n            let v: Vec<i64> = [x]\n            v.len\n        })\n        .sum()\n}\n\nfn main()\n    needs Out\n{\n    Out.println(\"{LENGTHS} {APPLIED} {NAMED} {DOUBLED} {SKIPPED:?}\")\n    provide Alloc = Arena(1.kib)\n    Out.println(\"{inside()}\")\n    let c = comptime apply(|x| {\n        let v: Vec<i64> = [x]\n        v.len\n    })\n    Out.println(\"{c}\")\n}\n",
    "// 317\nfn first_of(x: i64) -> usize\n    needs Alloc\n{\n    let v: Vec<i64> = [x]\n    v.len\n}\n\nfn twice(x: i64) -> Iter<i64>\n    needs Alloc\n{\n    let v: Vec<i64> = [x, x]\n    let v: Vec<i64> = [x, x]\n    yield v[0]\n    yield v[1]\n}\n\nfn apply(f: fn(i64) -> usize) -> usize { f(2) }\n\nconst LENGTHS: usize = [1i64, 2]\n    .iter()\n    .map(|x| {\n        let v: Vec<i64> = [x, x]\n        v.len\n    })\n    .sum()\n\nconst APPLIED: usize = apply(|x| {\n    let v: Vec<i64> = [x]\n    v.len\n})\n\nfn inside() -> usize\n    needs Alloc\n{\n    comptime [1i64, 2, 3]\n        .iter()\n        .map(|x| {\n            let v: Vec<i64> = [x]\n            v.len\n        })\n        .sum()\n}\n\n\nconst NAMED: usize = apply(first_of)\nconst DOUBLED: i64 = twice(3).map(|x| x + (twice(x).max() else { 0 })).sum()\nconst SKIPPED: Option<i64> = (0..3i64).iter().skip_while(|x| [x] == [0]).min()\n\nfn main()\n    needs Out\n{\n    Out.println(\"{LENGTHS} {APPLIED} {NAMED} {DOUBLED} {SKIPPED:?}\")\n    provide Alloc = Arena(1.kib)\n    Out.println(\"{inside()}\")\n    let c = comptime apply(|x| {\n        let v: Vec<i64> = [x]\n        v.len\n    })\n    Out.println(\"{c}\")\n}\n",
), (
    "a name of a type that a derive sees stands for that of another module",
    "use std.sync.Atomics as P\n\ncomptime fn derive_homes(t: Type) -> Code {\n    var all = \"\"\n    for f in t.fields { all = \"{all} {f.name}:{f.ty.args[0].module}\" }\n    quote {\n        impl $(t.name) { fn homes() -> str { $all } }\n    }\n}\n\n@derive(Homes)\nstruct S { a: Option<P<u32>> }\n\nfn main()\n    needs Out\n{\n    Out.println(S.homes())\n}\n",
    "use std.refs.Ref as P\n\ncomptime fn derive_homes(t: Type) -> Code {\n    var all = \"\"\n    for f in t.fields { all = \"{all} {f.name}:{f.ty.args[0].module}\" }\n    quote {\n        impl $(t.name) { fn homes() -> str { $all } }\n    }\n}\n\n@derive(Homes)\nstruct S { a: Option<P<u32>> }\n\nfn main()\n    needs Out\n{\n    Out.println(S.homes())\n}\n",
), (
    "a kernel names a type that is imported by another name from now on",
    "use std.shader\nuse std.shader.At\nuse std.sync.Atomics\n\nfn third(x: u32) -> u32 {\n    if x == 3 { panic(\"three is too many\") }\n    x / (x - 1)\n}\n\nfn main()\n    needs Out, Alloc\n{\n    for troubles in [divided.code().troubles, counted.code().troubles] {\n        var all = troubles.lines().filter_map(|t| t.split_once(\".dream:\")).map(|t| t.1).collect()\n        all.sort()\n        for said in all { Out.println(said) }\n        Out.println(\"\")\n    }\n}\n\n@shader.kernel(64)\nfn divided(at: At, mut values: [u32]) {\n    values[at.index] = third(values[at.index])\n    assert values[at.index] < 7\n    let some = if values[at.index] == 1 { None } else { Some(4u32) }\n    values[at.index] = some.unwrap()\n}\n\n@shader.kernel(64)\nfn counted(at: At, values: [u32], counts: Atomics<u32>) {\n    counts.at((values[at.index] >> 24) as usize).add(1)\n}\n",
    "use std.shader\nuse std.shader.At as other\nuse std.sync.Atomics\n\nfn counted(x: u32) -> u32 {\n    if x == 3 { panic(\"three is too many\") }\n    x / (x - 1)\n}\n\nfn main()\n    needs Out, Alloc\n{\n    for troubles in [divided.code().troubles, counted.code().troubles] {\n        var all = troubles.lines().filter_map(|t| t.split_once(\".dream:\")).map(|t| t.1).collect()\n        all.sort()\n        for said in all { Out.println(said) }\n        Out.println(\"\")\n    }\n}\n\n@shader.kernel(64)\nfn divided(at: At, mut values: [u32]) {\n    values[at.index] = third(values[at.index])\n    assert values[at.index] < 7\n    let some = if values[at.index] == 1 { None } else { Some(4u32) }\n    values[at.index] = some.unwrap()\n}\n\n@shader.kernel(64)\nfn counted(at: At, values: [u32], counts: Atomics<u32>) {\n    counts.at((values[at.index] >> 24) as usize).add(1)\n}\n",
), (
    "a function that got a callback in a struct keeps it from now on, and the text that it shows is given a name by whoever calls it",
    "use std.alloc.Heap\n\nstruct Kept { f: Vec<move fn() -> usize needs Out> }\nstruct Runs { f: move fn() -> usize needs Out }\n\nimpl Kept {\n    fn keep_runs(mut self, move r: Runs)\n        needs Alloc\n    {\n    }\n}\n\nfn text(t: str) -> usize\n    needs Out\n{\n    Out.println(\"|{t}\");\n    t.len\n}\n\nfn start(mut c: Kept, s: str)\n    needs Alloc\n{\n    for _ in 0..3 {\n        let w: str = \"{s} struct\"\n        c.keep_runs(move Runs { f: move || text(w) })\n    }\n}\n\nfn main()\n    needs Out\n{\n    provide Alloc = Heap {}\n    var k = Kept { f: [] }\n    start(mut k, \"abc and more\")\n    let z: [String] = [\"zzzzzzzzzzzzzzzzz {3}\".to_string(), \"yyyyyyyyyyyyyyyyy {3}\".to_string()]\n    for i in 0..k.f.len { _ = (k.f[i])() }\n    Out.println(z[0])\n}\n",
    "use std.alloc.Heap\n\nstruct Kept { f: Vec<move fn() -> usize needs Out> }\nstruct Runs { f: move fn() -> usize needs Out }\n\nimpl Kept {\n    fn keep_runs(mut self, move r: Runs)\n        needs Alloc\n    {\n        self.f.push(move r.f)\n    }\n}\n\nfn text(t: str) -> usize\n    needs Out\n{\n    Out.println(\"|{t}\");\n    t.len\n}\n\nfn start(mut c: Kept, s: str)\n    needs Alloc\n{\n    for _ in 0..3 {\n        let w: str = \"{s} struct\"\n        c.keep_runs(move Runs { f: move || text(w) })\n    }\n}\n\nfn main()\n    needs Out\n{\n    provide Alloc = Heap {}\n    var k = Kept { f: [] }\n    start(mut k, \"abc and more\")\n    let z: [String] = [\"zzzzzzzzzzzzzzzzz {3}\".to_string(), \"yyyyyyyyyyyyyyyyy {3}\".to_string()]\n    for i in 0..k.f.len { _ = (k.f[i])() }\n    Out.println(z[0])\n}\n",
), (
    "a function that got a callback in a struct keeps it from now on, and the text that it shows stands in a list",
    "use std.alloc.Heap\n\nstruct Kept { f: Vec<move fn() -> usize needs Out> }\nstruct Runs { f: move fn() -> usize needs Out }\n\nimpl Kept {\n    fn keep_runs(mut self, move r: Runs)\n        needs Alloc\n    {\n    }\n}\n\nfn text(t: str) -> usize\n    needs Out\n{\n    Out.println(\"|{t}\");\n    t.len\n}\n\nfn start(mut c: Kept, s: str)\n    needs Alloc\n{\n    for v in [\"{s} struct\"] { c.keep_runs(move Runs { f: move || text(v) }) }\n}\n\nfn main()\n    needs Out\n{\n    provide Alloc = Heap {}\n    var k = Kept { f: [] }\n    start(mut k, \"abc and more\")\n    let z: [String] = [\"zzzzzzzzzzzzzzzzz {3}\".to_string(), \"yyyyyyyyyyyyyyyyy {3}\".to_string()]\n    for i in 0..k.f.len { _ = (k.f[i])() }\n    Out.println(z[0])\n}\n",
    "use std.alloc.Heap\n\nstruct Kept { f: Vec<move fn() -> usize needs Out> }\nstruct Runs { f: move fn() -> usize needs Out }\n\nimpl Kept {\n    fn keep_runs(mut self, move r: Runs)\n        needs Alloc\n    {\n        self.f.push(move r.f)\n    }\n}\n\nfn text(t: str) -> usize\n    needs Out\n{\n    Out.println(\"|{t}\");\n    t.len\n}\n\nfn start(mut c: Kept, s: str)\n    needs Alloc\n{\n    for v in [\"{s} struct\"] { c.keep_runs(move Runs { f: move || text(v) }) }\n}\n\nfn main()\n    needs Out\n{\n    provide Alloc = Heap {}\n    var k = Kept { f: [] }\n    start(mut k, \"abc and more\")\n    let z: [String] = [\"zzzzzzzzzzzzzzzzz {3}\".to_string(), \"yyyyyyyyyyyyyyyyy {3}\".to_string()]\n    for i in 0..k.f.len { _ = (k.f[i])() }\n    Out.println(z[0])\n}\n",
), (
    "a type is an error only for a function that is left out for the errors around it",
    "fn many<T>(move one: Maker<T>) -> Maker<Vec<T>>\n{\n    Maker { run: move |n: usize| {\n        var out: Vec<T> = []\n        move out\n    } }\n}\nfn longer(move one: Maker<String>) -> Maker<String>\n{\n    Maker { run: move |n: usize| {\n    } }\n}\nstruct Miss { at: usize }\nstruct Maker<T> { run: move fn(usize) -> T needs Alloc fails Miss }\n",
    "fn many<T>(move one: Maker<T>) -> Maker<Vec<T>>\n{\n    Maker { run: move |n: usize| {\n        var out: Vec<T> = []\n        move out\n    } }\n}\nfn longer(move one: Maker<String>) -> Maker<String>\n    fn more(self) -> u32 { 1 }\n{\n    Maker { run: move |n: usize| {\n    } }\n}\nstruct Miss { at: usize }\nstruct Maker<T> { run: move fn(usize) -> T needs Alloc fails Miss }\n",
), (
    "a function lacks what it must prove, which is told once an error in a function it rests on is gone",
    "trait Card {\n    fn made(key: u64) -> Self\n        needs Alloc\n    fn key(self) -> u64\n}\nimpl Card for Vec<u64> {\n    fn made(key: u64) -> Vec<u64>\n        needs Alloc\n    {\n    }\n    fn key(self) -> u64 { 3 }\n}\nfn at(xs: [u64], i: usize) -> u64\n    requires i < xs.len\n{\n    xs[i]\n}\nfn nth<T: Card>(x: T, xs: [u64], i: usize) -> u64 {\n    at(xs, i) + x.key() % 3\n}\nfn main()\n    needs Alloc, Out\n{\n    let v: Vec<u64> = [3]\n    let n = nth<Vec<u64>>(v, [1, 2, 3], 7)\n    Out.println(\"{n}\")\n}\n",
    "trait Card {\n    fn made(key: u64) -> Self\n        needs Alloc\n    fn key(self) -> u64\n}\nimpl Card for Vec<u64> {\n    fn made(key: u64) -> Vec<u64>\n        needs Alloc\n    {\n        [key, 1]\n    }\n    fn key(self) -> u64 { 3 }\n}\nfn at(xs: [u64], i: usize) -> u64\n    requires i < xs.len\n{\n    xs[i]\n}\nfn nth<T: Card>(x: T, xs: [u64], i: usize) -> u64 {\n    at(xs, i) + x.key() % 3\n}\nfn main()\n    needs Alloc, Out\n{\n    let v: Vec<u64> = [3]\n    let n = nth<Vec<u64>>(v, [1, 2, 3], 7)\n    Out.println(\"{n}\")\n}\n",
), (
    "the check of trusted code asks for a constant that was left out for its errors",
    "@trusted\n\nfn first() {}\n\n@trusted\nconst ROOM: usize = 1 << 25\n\nfn main()\n    needs Out, Alloc\n{\n    let p = Alloc.alloc(ROOM, 16)\n    p.add(20_000_000).store(5)\n    Out.println(\"{p.add(20_000_001).load()}\")\n}\n",
    "@trusted\n\nfn first() {}\n\nconst ROOM: usize = 1 << 25\n\nfn main()\n    needs Out, Alloc\n{\n    let p = Alloc.alloc(ROOM, 16)\n    p.add(20_000_000).store(5)\n    Out.println(\"{p.add(20_000_001).load()}\")\n}\n",
), (
    "a kernel with a mistake moves in a file whose last `{` is open",
    "use std.macros.{Code, Item, MacroError, Tokens}\nuse std.shader\n\npub struct Pair { a: [i32], b: [i32] }\n\nmacro paired(args: Tokens, item: Item) -> Item\n    fails MacroError\n{\n    let made = Code.ident(\"both\")\n    item.beside(quote {\n        fn $made(x: [i32], y: [i32]) -> Pair from (x, y) { Pair { a: x, b: y } }\n    })\n}\n\n@paired\nfn first(x: [i32]) -> i32 { x[0] }\n\n@shader.kernel(8)\nfn doubled(at: shader.At, mut here: u32) { here = at.index * 2 }\n\nmacro elements(args: Tokens, item: Item) -> Item {\n    let texts: Vec<Code> =\n        item.params.iter().map(|p| Code.str(p.ty.unwrap().args[0].text)).collect()\n    item.beside(quote { const ELEMENTS: [str; 3] = [$(texts.join(\", \"))] })\n}\n\n@elements\nfn nested(a: [[f32; 2]], b: [[i32; 3]; 4], c: [u8; 2]) -> usize { a.len + b.len + c.len }\n\nfn main()\n    needs Out\n{\n    let pair = both([1, 2], [3])\n    var here = 0u32\n    doubled(shader.At { index: 21, count: 64 }, mut here)\n    Out.println(\"{first(pair.a)} {pair.b.len} {here} {ELEMENTS:?} {nested([], [[0; 3]; 4], [1, 2])}\")\n",
    "use std.macros.{Code, Item, MacroError, Tokens}\nuse std.shader\n\npub struct Pair { a: [i32], b: [i32] }\n\nmacro paired(args: Tokens, item: Item) -> Item\n    fails MacroError\n{\n    let made = Code.ident(\"both\")\n    item.beside(quote {\n        fn $made(x: [i32], y: [i32]) -> Pair from (x, y) { Pair { a: x, b: y } }\n    })\n}\n\n@paired\nfn first(x: [i32]) -> i32 { x[0] }\n\nmacro elements(args: Tokens, item: Item) -> Item {\n    let texts: Vec<Code> =\n        item.params.iter().map(|p| Code.str(p.ty.unwrap().args[0].text)).collect()\n    item.beside(quote { const ELEMENTS: [str; 3] = [$(texts.join(\", \"))] })\n}\n\n\n@shader.kernel(8)\nfn doubled(at: shader.At, mut here: u8) { here = at.index * 2 }\n\n@elements\nfn nested(a: [[f32; 2]], b: [[i32; 3]; 4], c: [u8; 2]) -> usize { a.len + b.len + c.len }\n\nfn main()\n    needs Out\n{\n    let pair = both([1, 2], [3])\n    var here = 0u32\n    doubled(shader.At { index: 21, count: 64 }, mut here)\n    Out.println(\"{first(pair.a)} {pair.b.len} {here} {ELEMENTS:?} {nested([], [[0; 3]; 4], [1, 2])}\")\n",
), (
    "an item moves in a module whose items a macro lists",
    "struct Inner { hits: u32 }\n\nstruct Outer { inner: Inner }\n\nuse std.macros.{Code, Module, Tokens}\n\nmacro told(input: Tokens) -> Code {\n    var said: String = \"\"\n    for i in Module.here().items() { said.push_str(\"{i.name} \") }\n    Code.str(said)\n}\n\nfn main() needs Out {\n    Out.println(told! {})\n}\n",
    "struct Outer { inner: Inner }\n\nstruct Inner { hits: u32 }\n\nuse std.macros.{Code, Module, Tokens}\n\nmacro told(input: Tokens) -> Code {\n    var said: String = \"\"\n    for i in Module.here().items() { said.push_str(\"{i.name} \") }\n    Code.str(said)\n}\n\nfn main() needs Out {\n    Out.println(told! {})\n}\n",
), (
    "a function that a shader calls works out something else before it runs",
    "use std.shader\nuse std.shader.{Group, Scatter}\n\nfn is_far_off(limit: u32, groups: u32) -> bool {\n    return limit *% 3 > groups *% 16\n}\n\n@shader.kernel(64)\nfn chooses(group: Group<64>, limit: u32, values: [u32], out: Scatter<u32>) {\n    let is_far = is_far_off(limit, group.groups())\n    let own = group.each(|k| if is_far { k.index } else { values[k.index + limit] })\n    let sum = group.fold(own, |a, b| a +% b)\n    group.run(|k| out.put(k.run, if is_far { sum } else { sum + 7 }))\n}\n\nfn main() needs Out {\n    Out.println(\"{is_far_off(3, 1)}\")\n}\n",
    "use std.shader\nuse std.shader.{Group, Scatter}\n\nfn is_far_off(limit: u32, groups: u32) -> bool {\n    return limit *% 5 > groups *% 16\n}\n\n@shader.kernel(64)\nfn chooses(group: Group<64>, limit: u32, values: [u32], out: Scatter<u32>) {\n    let is_far = is_far_off(limit, group.groups())\n    let own = group.each(|k| if is_far { k.index } else { values[k.index + limit] })\n    let sum = group.fold(own, |a, b| a +% b)\n    group.run(|k| out.put(k.run, if is_far { sum } else { sum + 7 }))\n}\n\nfn main() needs Out {\n    Out.println(\"{is_far_off(3, 1)}\")\n}\n",
), (
    "a function that a shader calls leaves nothing to work out before it runs",
    "use std.shader\nuse std.shader.{Group, Scatter}\n\nfn is_far_off(limit: u32, groups: u32) -> bool {\n    return limit *% 3 > groups *% 16\n}\n\n@shader.kernel(64)\nfn chooses(group: Group<64>, limit: u32, values: [u32], out: Scatter<u32>) {\n    let is_far = is_far_off(limit, group.groups())\n    let own = group.each(|k| if is_far { k.index } else { values[k.index + limit] })\n    let sum = group.fold(own, |a, b| a +% b)\n    group.run(|k| out.put(k.run, if is_far { sum } else { sum + 7 }))\n}\n\nfn main() needs Out {\n    Out.println(\"{is_far_off(3, 1)}\")\n}\n",
    "use std.shader\nuse std.shader.{Group, Scatter}\n\nfn is_far_off(limit: u32, groups: u32) -> bool {\n    return false\n}\n\n@shader.kernel(64)\nfn chooses(group: Group<64>, limit: u32, values: [u32], out: Scatter<u32>) {\n    let is_far = is_far_off(limit, group.groups())\n    let own = group.each(|k| if is_far { k.index } else { values[k.index + limit] })\n    let sum = group.fold(own, |a, b| a +% b)\n    group.run(|k| out.put(k.run, if is_far { sum } else { sum + 7 }))\n}\n\nfn main() needs Out {\n    Out.println(\"{is_far_off(3, 1)}\")\n}\n",
), (
    "a macro that makes nothing stands behind a name that is gone",
    "fn main() needs Out {\n    Out.println(\"{number()} {nothing! {}}\")\n}\n\nmacro nothing(input: Tokens) -> Code {\n    quote {}\n}\n\nfn number() -> u32 { 5 }\n",
    "fn main() needs Out {\n    Out.println(\"{numbers()} {nothing! {}}\")\n}\n\nmacro nothing(input: Tokens) -> Code {\n    quote {}\n}\n\nfn number() -> u32 { 5 }\n",
), (
    "a generator that is kept in a name gets a `defer`",
    "use std.alloc.Heap\nuse std.refs.Ref\n\nfn noted(k: u32, open: Ref<u32>) -> Iter<u32> {\n    open.set(open.get() + 1)\n    yield k\n    yield k + 1\n}\n\nfn anew(k: u32, open: Ref<u32>) -> u32 {\n    var it\n    it = noted(k, open)\n    let first = it.next() else { 0 }\n    it = noted(k + 5, open)\n    first + (it.next() else { 0 })\n}\n\nfn main() needs Out {\n    provide Alloc = Heap {}\n    let open = Ref.new(100u32)\n    Out.println(\"{anew(2, open)} {open.get()}\")\n}\n",
    "use std.alloc.Heap\nuse std.refs.Ref\n\nfn noted(k: u32, open: Ref<u32>) -> Iter<u32> {\n    open.set(open.get() + 1)\n    defer open.set(open.get() - 10)\n    yield k\n    yield k + 1\n}\n\nfn anew(k: u32, open: Ref<u32>) -> u32 {\n    var it\n    it = noted(k, open)\n    let first = it.next() else { 0 }\n    it = noted(k + 5, open)\n    first + (it.next() else { 0 })\n}\n\nfn main() needs Out {\n    provide Alloc = Heap {}\n    let open = Ref.new(100u32)\n    Out.println(\"{anew(2, open)} {open.get()}\")\n}\n",
), (
    "a generator that is kept in a name loses its `defer`",
    "use std.alloc.Heap\nuse std.refs.Ref\n\nfn noted(k: u32, open: Ref<u32>) -> Iter<u32> {\n    open.set(open.get() + 1)\n    defer open.set(open.get() - 10)\n    yield k\n    yield k + 1\n}\n\nfn anew(k: u32, open: Ref<u32>) -> u32 {\n    var it\n    it = noted(k, open)\n    let first = it.next() else { 0 }\n    it = noted(k + 5, open)\n    first + (it.next() else { 0 })\n}\n\nfn main() needs Out {\n    provide Alloc = Heap {}\n    let open = Ref.new(100u32)\n    Out.println(\"{anew(2, open)} {open.get()}\")\n}\n",
    "use std.alloc.Heap\nuse std.refs.Ref\n\nfn noted(k: u32, open: Ref<u32>) -> Iter<u32> {\n    open.set(open.get() + 1)\n    yield k\n    yield k + 1\n}\n\nfn anew(k: u32, open: Ref<u32>) -> u32 {\n    var it\n    it = noted(k, open)\n    let first = it.next() else { 0 }\n    it = noted(k + 5, open)\n    first + (it.next() else { 0 })\n}\n\nfn main() needs Out {\n    provide Alloc = Heap {}\n    let open = Ref.new(100u32)\n    Out.println(\"{anew(2, open)} {open.get()}\")\n}\n",
), (
    "a type that a function copied by a macro names is no longer imported",
    "use std.shader\nuse std.shader.{Group, Scatter}\n\nfn main()\n    needs Out\n{\n    let values: [u32] = [5, 9]\n    var found = [0u32; 6]\n    counted(Group.of(0, 16), values, Scatter.into(mut found))\n    Out.println(\"{found:?}\")\n}\n\n@shader.kernel(16)\nfn counted(group: Group<16>, values: [u32], out: Scatter<u32>) {\n    let most = group.fold(group.each(|k| if k.run < values.len as u32 { values[k.run] } else { 0 }), |a, b| a.max(b))\n    group.run(|k| if k.index == 4 { out.put(4, most) })\n}\n",
    "use std.shader\n\nfn main()\n    needs Out\n{\n    let values: [u32] = [5, 9]\n    var found = [0u32; 6]\n    counted(Group.of(0, 16), values, Scatter.into(mut found))\n    Out.println(\"{found:?}\")\n}\n\n@shader.kernel(16)\nfn counted(group: Group<16>, values: [u32], out: Scatter<u32>) {\n    let most = group.fold(group.each(|k| if k.run < values.len as u32 { values[k.run] } else { 0 }), |a, b| a.max(b))\n    group.run(|k| if k.index == 4 { out.put(4, most) })\n}\n",
), (
    "a function that is named like a word of the language is gone",
    "fn exists(a: u32) -> bool { a > 1 }\n\nfn main() { assert !exists(1) }\n",
    "fn main() { assert !exists(1) }\n",
), (
    "a module keeps the second of its two marks",
    "@trusted\n// 752\n@trusted\n\nfn main() {}\n",
    "// 752\n@trusted\n\nfn main() {}\n",
), (
    "the mark of a module moves behind another one",
    "// 752\n@trusted\n\nfn main() {}\n",
    "@trusted\n// 752\n@trusted\n\nfn main() {}\n",
), (
    "a function that drops what it replaces has no allocator of its own any more",
    "fn replace<T>(mut at: T, move v: T)\n    needs Alloc\n{\n    at = move v\n}\n\nfn blocks(n: u64) -> Vec<Vec<u64>>\n    needs Alloc\n{\n    var more: Vec<Vec<u64>> = []\n    for i in 0..n { more.push([i; 200]) }\n    more\n}\n\nfn main()\n    needs Out\n{\n    provide Alloc = Heap {}\n    let some = blocks(4)\n    for x in move some {\n        provide Alloc = Heap {}\n        var y: Vec<u64> = [1; 200]\n        replace(mut y, move x)\n    }\n    Out.println(\"done\")\n}\n",
    "fn replace<T>(mut at: T, move v: T)\n{\n    at = move v\n}\n\nfn blocks(n: u64) -> Vec<Vec<u64>>\n    needs Alloc\n{\n    var more: Vec<Vec<u64>> = []\n    for i in 0..n { more.push([i; 200]) }\n    more\n}\n\nfn main()\n    needs Out\n{\n    provide Alloc = Heap {}\n    let some = blocks(4)\n    for x in move some {\n        provide Alloc = Heap {}\n        var y: Vec<u64> = [1; 200]\n        replace(mut y, move x)\n    }\n    Out.println(\"done\")\n}\n",
), (
    "a result comes from one more argument, and a caller has changed that one",
    "fn pick(a: str, b: str) -> str from a { if b.len > 1 { a } else { \"\" } }\n\nfn use_it() -> usize\n    needs Alloc\n{\n    var b = \"b\".to_string()\n    let r = pick(\"a\", b)\n    b.clear()\n    r.len\n}\n\nfn main() {}\n",
    "fn pick(a: str, b: str) -> str from (a, b) { if b.len > 1 { a } else { \"\" } }\n\nfn use_it() -> usize\n    needs Alloc\n{\n    var b = \"b\".to_string()\n    let r = pick(\"a\", b)\n    b.clear()\n    r.len\n}\n\nfn main() {}\n",
), (
    "a method of a trait stores no more what it is given",
    "trait Cut {\n    fn cut(self, line: str, mut out: Vec<str> from line)\n        needs Alloc\n}\nstruct Comma {}\nimpl Cut for Comma {\n    fn cut(self, line: str, mut out: Vec<str>)\n        needs Alloc\n    {\n        out.push(line)\n    }\n}\nfn main() {}\n",
    "trait Cut {\n    fn cut(self, line: str, mut out: Vec<str>)\n        needs Alloc\n}\nstruct Comma {}\nimpl Cut for Comma {\n    fn cut(self, line: str, mut out: Vec<str>)\n        needs Alloc\n    {\n        out.push(line)\n    }\n}\nfn main() {}\n",
), (
    "a callback may store what it is given",
    "fn each(f: fn(line: str, mut out: Vec<str>), mut out: Vec<str>) { f(\"a\", mut out) }\n\nfn main()\n    needs Alloc\n{\n    var out: Vec<str> = []\n    each(|l, mut o| o.push(l), mut out)\n}\n",
    "fn each(f: fn(line: str, mut out: Vec<str> from line), mut out: Vec<str> from f) { f(\"a\", mut out) }\n\nfn main()\n    needs Alloc\n{\n    var out: Vec<str> = []\n    each(|l, mut o| o.push(l), mut out)\n}\n",
), (
    "a second global variable is written before the first one",
    "fn a() {}\n\nlet y = 1\n\nfn main() {}\n",
    "let x = 1\n\nfn a() {}\n\nlet y = 1\n\nfn main() {}\n",
), (
    "statements outside of a function are gone, others stay",
    "return 1\n\nfn a() {}\n\nenum E { A = 1 }\n\nenum F { B = 1 }\n\nreturn 2\n\nfn main() {}\n",
    "fn a() {}\n\nenum F { B = 1 }\n\nreturn 2\n\nfn main() {}\n",
), (
    "what cannot be proven of an iterator is not shown beside a syntax error",
    "fn odd(xs: [i64]) -> Iter<i64>\n    ensures result == result\n{ for x in xs { yield x } }\nfn main() {}\n",
    "fn ends() -> Iter<i64<= { yield 1 }\nfn odd(xs: [i64]) -> Iter<i64>\n    ensures result == result\n{ for x in xs { yield x } }\nfn main() {}\n",
), (
    "one of two brackets that are never closed is gone, it was the one that was reported",
    "fn a(mut x( u32, y: u32) -> u32 {\n    1\n}\n\nfn b() {}\n\nfn c(mut x( u32, y: u32) -> u32 {\n    2\n}\n\nfn main() {}\n",
    "fn a(mut x( u32, y: u32) -> u32 {\n    1\n}\n\nfn b() {}\n\nfn main() {}\n",
), (
    "a trait of a type of std has the name of a new type",
    "trait More {\n    fn more(self) -> u32 { 1 }\n}\nimpl<T: Clone> More for Vec<T> {}\nfn all(xs: Vec<u8>) -> u32 { xs.more() }\nfn main() {\n    let _ = all([1u8])\n}\n",
    "struct More { a: u32 }\ntrait More {\n    fn more(self) -> u32 { 1 }\n}\nimpl<T: Clone> More for Vec<T> {}\nfn all(xs: Vec<u8>) -> u32 { xs.more() }\nfn main() {\n    let _ = all([1u8])\n}\n",
), (
    "a function with functions in it was in front of a function that is read again",
    "fn get<T>(xs: [T], i: usize) -> T
    requires i < xs.len
{
}
fn total(xs: [u32]) -> u32 {
fn complete_search<T: Ord>(xs: [T], key: T) -> Option<usize>
fn get<T>(xs: [T], i: usize) -> T
    requires i < xs.len
}
fn skewed(a: Stats, b: Stats) -> Stats {
}
",
    "fn get<T>(xs: [T], i: usize) -> T
fn get>T>(xs: [T], i: usize) -> T
    requires i < xs.len
{
}
fn complete_search<T: Ord>(xs: [T], key: T) -> Option<usize>
fn get<T>(xs: [T], i: usize) -> T
    requires i < xs.len
{
}
fn skewed(a: Stats, b: Stats) -> Stats {
}
",
), (
    "the length of an array above a brace that is not closed",
    "struct Node {
    w: i64
}

fn size() -> usize { 0 + 1 }

fn room() -> u8 {
    let all = [7u8; size() + 1]
    all[0]
}

ghost fn has(n: Node)
    ensures 1 == 2
{
}

ghost fn leapfrog(a: i64, b: i64)
    ensures 1 == 2
{
    if a > b {
        assert 1 == 2 by leapfrog(a - 1, b - 1)
     else {
        assert 1 == 2 by leapfrog(b + 1, a)
    }
}
",
    "struct Other {
    w: i64
}

fn size() -> usize { 0 + 1 }

fn room() -> u8 {
    let all = [7u8; size() + 1]
    all[0]
}

ghost fn has(n: Other)
    ensures 1 == 2
{
}

ghost fn leapfrog(a: i64, b: i64)
    ensures 1 == 2
{
    if a > b {
        assert 1 == 2 by leapfrog(a - 1, b - 1)
     else {
        assert 1 == 2 by leapfrog(b + 1, a)
    }
}
",
), (
    "the method that lends is gone",
    "struct In { n: u64 }\nstruct Small { n: i8 }\n@lends(kept)\nstruct Held { a: In, b: Small }\nimpl Held { fn kept(self) -> view In { self.a } }\nfn made() -> Held { Held { a: In { n: 7 }, b: Small { n: 1 } } }\nfn main() needs Out { Out.println(\"{made().n}\") }\n",
    "struct In { n: u64 }\nstruct Small { n: i8 }\n@lends(kept)\nstruct Held { a: In, b: Small }\nfn made() -> Held { Held { a: In { n: 7 }, b: Small { n: 1 } } }\nfn main() needs Out { Out.println(\"{made().n}\") }\n",
), (
    "the method that lends comes",
    "struct In { n: u64 }\nstruct Small { n: i8 }\n@lends(kept)\nstruct Held { a: In, b: Small }\nfn made() -> Held { Held { a: In { n: 7 }, b: Small { n: 1 } } }\nfn main() needs Out { Out.println(\"{made().n}\") }\n",
    "struct In { n: u64 }\nstruct Small { n: i8 }\n@lends(kept)\nstruct Held { a: In, b: Small }\nimpl Held { fn kept(self) -> view In { self.a } }\nfn made() -> Held { Held { a: In { n: 7 }, b: Small { n: 1 } } }\nfn main() needs Out { Out.println(\"{made().n}\") }\n",
), (
    "a type lends something else",
    "struct In { n: u64 }\nstruct Small { n: i8 }\n@lends(kept)\nstruct Held { a: In, b: Small }\nimpl Held { fn kept(self) -> view In { self.a } }\nfn made() -> Held { Held { a: In { n: 7 }, b: Small { n: 1 } } }\nfn main() needs Out { Out.println(\"{made().n}\") }\n",
    "struct In { n: u64 }\nstruct Small { n: i8 }\n@lends(kept)\nstruct Held { a: In, b: Small }\nimpl Held { fn kept(self) -> view Small { self.b } }\nfn made() -> Held { Held { a: In { n: 7 }, b: Small { n: 1 } } }\nfn main() needs Out { Out.println(\"{made().n}\") }\n",
), (
    "a type lends no longer",
    "struct In { n: u64 }\nstruct Small { n: i8 }\n@lends(kept)\nstruct Held { a: In, b: Small }\nimpl Held { fn kept(self) -> view In { self.a } }\nfn made() -> Held { Held { a: In { n: 7 }, b: Small { n: 1 } } }\nfn main() needs Out { Out.println(\"{made().n}\") }\n",
    "struct In { n: u64 }\nstruct Small { n: i8 }\nstruct Held { a: In, b: Small }\nimpl Held { fn kept(self) -> view In { self.a } }\nfn made() -> Held { Held { a: In { n: 7 }, b: Small { n: 1 } } }\nfn main() needs Out { Out.println(\"{made().n}\") }\n",
), (
    "the type of a function of C changed",
    "@trusted

foreign \"c\" {
    fn div(a: i32, b: i32) -> i32
        needs ()
}

fn half(n: i32) -> i32 { div(n, 2) }

fn main() {}
",
    "@trusted

foreign \"c\" {
    fn div(a: i64, b: i32) -> i32
        needs ()
}

fn half(n: i32) -> i32 { div(n, 2) }

fn main() {}
",
), (
    "what C has stayed beside a new function",
    "@trusted

foreign \"c\" {
    struct Pair { a: i32, b: i32 }
    fn abs(n: i32) -> i32
        needs ()
}

fn sum(p: Pair) -> i32 { abs(p.a) + p.b }

fn three() -> i32 { sum(Pair { a: 1, b: 2 }) }

fn main() {}
",
    "@trusted

foreign \"c\" {
    struct Pair { a: i32, b: i32 }
    fn abs(n: i32) -> i32
        needs ()
}

fn sum(p: Pair) -> i32 { abs(p.a) + p.b }

fn drei() -> i32 { sum(Pair { a: 1, b: 2 }) }

fn more() -> i32 { sum(Pair { a: 5, b: 6 }) + abs(1) }

fn main() {}
",
), (
    "the last declaration of C goes",
    "@trusted\nforeign \"c\" {\n    fn labs(a: i64) -> i64\n}\n\nstruct Rows { a: u32 }\n\nfn main() {}\n",
    "@trusted\nstruct Rows { a: u32 }\n\nfn size() -> usize { 1 }\n\nfn main() {}\n",
), (
    "one of two declarations of C goes",
    "@trusted\nforeign \"c\" {\n    fn labs(a: i64) -> i64\n}\n\nforeign struct Pair { a: i64 }\n\nfn main() {}\n",
    "@trusted\nforeign struct Pair { a: i64 }\n\nfn main() {}\n",
), (
    "the import of what C has goes",
    "use std.c\n\nfn main() {}\n",
    "fn main() {}\n",
), (
    "the only type of a function of C goes from a body",
    "@trusted\nfn main() {\n    let f: Option<foreign fn(i32) -> i32> = None\n    assert f is None\n}\n",
    "@trusted\nfn main() {\n    let f: Option<fn(i32) -> i32> = None\n    assert f is None\n}\n",
), (
    "the only type of a function of C goes from a head",
    "@trusted\nfn none(f: Option<foreign fn(i32) -> i32>) -> bool { f is None }\n\nfn main() {}\n",
    "@trusted\nfn none(f: Option<u32>) -> bool { f is None }\n\nfn main() {}\n",
), (
    "an impl whose macro makes a constant gets another method",
    "macro told(args: Tokens, item: Item) -> Code fails MacroError {\n    let name = Code.ident(args[0].text)\n    let text = item.name\n    quote { const $name: str = $text }\n}\n\nstruct P { a: i64 }\n\n@told(e)\nimpl P {\n    fn first(self) -> i64 { self.a }\n}\n\nfn main()\n    needs Out\n{\n    Out.println(\"{e} {P { a: 1 }.first()}\")\n}\n",
    "macro told(args: Tokens, item: Item) -> Code fails MacroError {\n    let name = Code.ident(args[0].text)\n    let text = item.name\n    quote { const $name: str = $text }\n}\n\nstruct P { a: i64 }\n\n@told(e)\nimpl P {\n    fn second(self) -> i64 { 2 }\n    fn first(self) -> i64 { self.a }\n}\n\nfn main()\n    needs Out\n{\n    Out.println(\"{e} {P { a: 1 }.first()}\")\n}\n",
), (
    "an impl whose macro makes a constant is broken no longer",
    "macro told(args: Tokens, item: Item) -> Code fails MacroError {\n    let name = Code.ident(args[0].text)\n    let text = item.name\n    quote { const $name: str = $text }\n}\n\nstruct P { a: i64 }\n\n@told(e)\nimpl P {\n    fn first(self) *> i64 { self.a }\n}\n\nfn main()\n    needs Out\n{\n    Out.println(\"{e} {P { a: 1 }.first()}\")\n}\n",
    "macro told(args: Tokens, item: Item) -> Code fails MacroError {\n    let name = Code.ident(args[0].text)\n    let text = item.name\n    quote { const $name: str = $text }\n}\n\nstruct P { a: i64 }\n\n@told(e)\nimpl P {\n    fn first(self) -> i64 { self.a }\n}\n\nfn main()\n    needs Out\n{\n    Out.println(\"{e} {P { a: 1 }.first()}\")\n}\n",
), (
    "a string that hid a bracket is closed",
    "fn first() {}\n)\n\nfn second() {}\n\nfn main() {\n    let a = \"\n}\n",
    "fn first() {}\n)\n\nfn second() {}\n\nfn main() {\n    let a = \"\"\n}\n",
), (
    "a line with a string that hid two brackets goes",
    "    }\n    fn see(mut self, a: i64, b: i64)\n    {\n}\nforeign \"c\" {\n    Out.println(\"{first {second}\")",
    "    }\n    fn see(mut self, a: i64, b: i64)\n    {\n}\nforeign \"c\" {\n",
), (
    "a method that an invariant asks says less, and the invariant no longer holds",
    "struct Line {\n    of: i64\n    invariant self.weight(3) >= self.of\n}\n\nimpl Line {\n    ghost fn weight(self, v: i64) -> i64 {\n        self.of + v * 0\n    }\n}\n\nfn doubled(n: i64) -> i64\n    requires 0 <= n && n < 1000\n{\n    let line = Line { of: n }\n    line.of + n\n}\n\nfn main()\n    needs Out\n{\n    Out.println(\"{doubled(4)}\")\n}\n",
    "struct Line {\n    of: i64\n    invariant self.weight(3) >= self.of\n}\n\nimpl Line {\n    ghost fn weight(self, v: i64) -> i64 {\n        self.of + v - 9\n    }\n}\n\nfn doubled(n: i64) -> i64\n    requires 0 <= n && n < 1000\n{\n    let line = Line { of: n }\n    line.of + n\n}\n\nfn main()\n    needs Out\n{\n    Out.println(\"{doubled(4)}\")\n}\n",
), (
    "an invariant with an error is checked again where it stands",
    "struct Total {\n        invariant t.values.len as i64 == i\n    }\n\nfn main() {}\n",
    "struct Total {\n        invariant t.values.len as i64 == i\n    }\n\nfn main() { }\n",
), (
    "an iterator no longer runs itself and needs no memory of its own",
    "struct Tree { value: i64, kids: Vec<Tree> }\n\nfn walk(t: Tree) -> Iter<i64>\n    needs Alloc\n{\n    yield t.value\n    for k in t.kids {\n        for x in walk(k) { yield x }\n    }\n}\n\nfn main()\n    needs Alloc\n{\n    let t = Tree { value: 1, kids: [Tree { value: 3, kids: [] }] }\n    var it = walk(t)\n}\n",
    "struct Tree { value: i64, kids: Vec<Tree> }\n\nfn walk(t: Tree) -> Iter<i64>\n    needs Alloc\n{\n    yield t.value\n    for k in t.kids {\n        yield k.value\n    }\n}\n\nfn main()\n    needs Alloc\n{\n    let t = Tree { value: 1, kids: [Tree { value: 3, kids: [] }] }\n    var it = walk(t)\n}\n",
), (
    "an iterator runs itself from now on",
    "struct Tree { value: i64, kids: Vec<Tree> }\n\nfn walk(t: Tree) -> Iter<i64>\n    needs Alloc\n{\n    yield t.value\n    for k in t.kids {\n        yield k.value\n    }\n}\n\nfn main()\n    needs Alloc\n{\n    let t = Tree { value: 1, kids: [Tree { value: 3, kids: [] }] }\n    var it = walk(t)\n}\n",
    "struct Tree { value: i64, kids: Vec<Tree> }\n\nfn walk(t: Tree) -> Iter<i64>\n    needs Alloc\n{\n    yield t.value\n    for k in t.kids {\n        for x in walk(k) { yield x }\n    }\n}\n\nfn main()\n    needs Alloc\n{\n    let t = Tree { value: 1, kids: [Tree { value: 3, kids: [] }] }\n    var it = walk(t)\n}\n",
), (
    "a promise is broken by a method and by the body it replaces",
    "trait Area {\n    fn area(self) -> i64\n    fn twice(self) -> i64\n        ensures false\n    {\n        self.area()\n    }\n}\n\nstruct Strip {}\n\nimpl Area for Strip {\n    fn area(self) -> i64 { 1 }\n    fn twice(self) -> i64 { -1 }\n}\n\nfn main() {}\n",
    "trait Area {\n    fn area(self) -> i64\n    fn twice(self) -> i64\n        ensures false\n    {\n        self.area() * 2\n    }\n}\n\nstruct Strip {}\n\nimpl Area for Strip {\n    fn area(self) -> i64 { 1 }\n    fn twice(self) -> i64 { -1 }\n}\n\nfn main() {}\n",
), (
    "a function that rests on a broken one breaks a promise, seen when the other is repaired",
    "struct List { all: Vec<i64> }\n\nimpl List {\n    fn first(self, xs: [i64]) -> i64\n        requires xs.len >= 2\n    {\n        xs[0] + xs[1]\n    }\n    fn add(mut self, xs: [i64]) -> i64 { self.first(xs) + self.walk(2) }\n    fn walk(mut self, n: i64) -> i64 { self.all[0] = n; self.visit(n) + 1 }\n    fn visit(mut self, n: i64) -> i64 { self.all[0] = n; choose(n) + 1 }\n}\n\nfn main()\n    needs Out, Alloc\n{\n    var l = List { all: [1] }\n    Out.println(\"{l.add([1, 2, 3])}\")\n}\n",
    "struct List { all: Vec<i64> }\n\nimpl List {\n    fn first(self, xs: [i64]) -> i64\n        requires xs.len >= 2\n    {\n        xs[0] + xs[1]\n    }\n    fn add(mut self, xs: [i64]) -> i64 { self.first(xs) + self.walk(2) }\n    fn walk(mut self, n: i64) -> i64 { self.all[0] = n; self.visit(n) + 1 }\n    fn visit(mut self, n: i64) -> i64 { self.all[0] = n; choose(n) + 1 }\n}\n\nfn main()\n    needs Out, Alloc\n{\n    var l = List { all: [1] }\n    Out.println(\"{l.add([1, 2, 3])}\")\n}\n\nfn choose(n: i64) -> i64 { n * 2 }\n",
), (
    "a method is no longer called through a table",
    "trait Shape {\n    fn area(self) -> i64\n    fn name(self) -> str\n}\nstruct Square { a: i64 }\nimpl Shape for Square {\n    fn area(self) -> i64 { self.a * self.a }\n    fn name(self) -> str { \"square\" }\n}\nstruct Strip { a: i64 }\nimpl Shape for Strip {\n    fn area(self) -> i64 { self.a }\n    fn name(self) -> str { \"strip\" }\n}\n\nfn total(all: Vec<any Shape>) -> i64 {\n    var sum = 0\n    for x in all { sum += x.area() }\n    sum\n}\n\nfn show(all: Vec<any Shape>)\n    needs Out\n{\n    for x in all { Out.println(x.name()) }\n}\n\nfn main()\n    needs Out, Alloc\n{\n    let all: Vec<any Shape> = [Square { a: 2 }, Strip { a: 3 }]\n    show(all)\n    Out.println(\"{total(all)}\")\n}\n",
    "trait Shape {\n    fn area(self) -> i64\n    fn name(self) -> str\n}\nstruct Square { a: i64 }\nimpl Shape for Square {\n    fn area(self) -> i64 { self.a * self.a }\n    fn name(self) -> str { \"square\" }\n}\nstruct Strip { a: i64 }\nimpl Shape for Strip {\n    fn area(self) -> i64 { self.a }\n    fn name(self) -> str { \"strip\" }\n}\n\nfn total(all: Vec<any Shape>) -> i64 {\n    var sum = 0\n    for x in all { sum += x.area() }\n    sum\n}\n\nfn show(all: Vec<any Shape>)\n    needs Out\n{\n    Out.println(\"{all.len}\")\n}\n\nfn main()\n    needs Out, Alloc\n{\n    let all: Vec<any Shape> = [Square { a: 2 }, Strip { a: 3 }]\n    show(all)\n    Out.println(\"{total(all)}\")\n}\n",
), (
    "a method is called through a table for the first time",
    "trait Shape {\n    fn area(self) -> i64\n    fn name(self) -> str\n}\nstruct Square { a: i64 }\nimpl Shape for Square {\n    fn area(self) -> i64 { self.a * self.a }\n    fn name(self) -> str { \"square\" }\n}\nstruct Strip { a: i64 }\nimpl Shape for Strip {\n    fn area(self) -> i64 { self.a }\n    fn name(self) -> str { \"strip\" }\n}\n\nfn total(all: Vec<any Shape>) -> i64 {\n    var sum = 0\n    for x in all { sum += x.area() }\n    sum\n}\n\nfn show(all: Vec<any Shape>)\n    needs Out\n{\n    Out.println(\"{all.len}\")\n}\n\nfn main()\n    needs Out, Alloc\n{\n    let all: Vec<any Shape> = [Square { a: 2 }, Strip { a: 3 }]\n    show(all)\n    Out.println(\"{total(all)}\")\n}\n",
    "trait Shape {\n    fn area(self) -> i64\n    fn name(self) -> str\n}\nstruct Square { a: i64 }\nimpl Shape for Square {\n    fn area(self) -> i64 { self.a * self.a }\n    fn name(self) -> str { \"square\" }\n}\nstruct Strip { a: i64 }\nimpl Shape for Strip {\n    fn area(self) -> i64 { self.a }\n    fn name(self) -> str { \"strip\" }\n}\n\nfn total(all: Vec<any Shape>) -> i64 {\n    var sum = 0\n    for x in all { sum += x.area() }\n    sum\n}\n\nfn show(all: Vec<any Shape>)\n    needs Out\n{\n    for x in all { Out.println(x.name()) }\n}\n\nfn main()\n    needs Out, Alloc\n{\n    let all: Vec<any Shape> = [Square { a: 2 }, Strip { a: 3 }]\n    show(all)\n    Out.println(\"{total(all)}\")\n}\n",
), (
    "a type no longer stands behind its trait",
    "trait Shape {\n    fn area(self) -> i64\n    fn name(self) -> str\n}\nstruct Square { a: i64 }\nimpl Shape for Square {\n    fn area(self) -> i64 { self.a * self.a }\n    fn name(self) -> str { \"square\" }\n}\nstruct Strip { a: i64 }\nimpl Shape for Strip {\n    fn area(self) -> i64 { self.a }\n    fn name(self) -> str { \"strip\" }\n}\n\nfn total(all: Vec<any Shape>) -> i64 {\n    var sum = 0\n    for x in all { sum += x.area() }\n    sum\n}\n\nfn show(all: Vec<any Shape>)\n    needs Out\n{\n    for x in all { Out.println(x.name()) }\n}\n\nfn main()\n    needs Out, Alloc\n{\n    let all: Vec<any Shape> = [Square { a: 2 }, Strip { a: 3 }]\n    show(all)\n    Out.println(\"{total(all)}\")\n}\n",
    "trait Shape {\n    fn area(self) -> i64\n    fn name(self) -> str\n}\nstruct Square { a: i64 }\nimpl Shape for Square {\n    fn area(self) -> i64 { self.a * self.a }\n    fn name(self) -> str { \"square\" }\n}\nstruct Strip { a: i64 }\nimpl Shape for Strip {\n    fn area(self) -> i64 { self.a }\n    fn name(self) -> str { \"strip\" }\n}\n\nfn total(all: Vec<any Shape>) -> i64 {\n    var sum = 0\n    for x in all { sum += x.area() }\n    sum\n}\n\nfn show(all: Vec<any Shape>)\n    needs Out\n{\n    for x in all { Out.println(x.name()) }\n}\n\nfn main()\n    needs Out, Alloc\n{\n    let all: Vec<any Shape> = [Square { a: 2 }, Square { a: 3 }]\n    show(all)\n    Out.println(\"{total(all)}\")\n}\n",
), (
    "a type stands behind its trait for the first time",
    "trait Shape {\n    fn area(self) -> i64\n    fn name(self) -> str\n}\nstruct Square { a: i64 }\nimpl Shape for Square {\n    fn area(self) -> i64 { self.a * self.a }\n    fn name(self) -> str { \"square\" }\n}\nstruct Strip { a: i64 }\nimpl Shape for Strip {\n    fn area(self) -> i64 { self.a }\n    fn name(self) -> str { \"strip\" }\n}\n\nfn total(all: Vec<any Shape>) -> i64 {\n    var sum = 0\n    for x in all { sum += x.area() }\n    sum\n}\n\nfn show(all: Vec<any Shape>)\n    needs Out\n{\n    for x in all { Out.println(x.name()) }\n}\n\nfn main()\n    needs Out, Alloc\n{\n    let all: Vec<any Shape> = [Square { a: 2 }, Square { a: 3 }]\n    show(all)\n    Out.println(\"{total(all)}\")\n}\n",
    "trait Shape {\n    fn area(self) -> i64\n    fn name(self) -> str\n}\nstruct Square { a: i64 }\nimpl Shape for Square {\n    fn area(self) -> i64 { self.a * self.a }\n    fn name(self) -> str { \"square\" }\n}\nstruct Strip { a: i64 }\nimpl Shape for Strip {\n    fn area(self) -> i64 { self.a }\n    fn name(self) -> str { \"strip\" }\n}\n\nfn total(all: Vec<any Shape>) -> i64 {\n    var sum = 0\n    for x in all { sum += x.area() }\n    sum\n}\n\nfn show(all: Vec<any Shape>)\n    needs Out\n{\n    for x in all { Out.println(x.name()) }\n}\n\nfn main()\n    needs Out, Alloc\n{\n    let all: Vec<any Shape> = [Square { a: 2 }, Strip { a: 3 }]\n    show(all)\n    Out.println(\"{total(all)}\")\n}\n",
), (
    "what stands behind a call that can fail is read from the text",
    "fn owner(name: str) -> u32\n    fails String\n    needs Alloc\n{\n    if name.len > 3 { fail name.to_string() }\n    7\n}\n\ntest \"owners\" {\n    expect try owner(\"nobody\") is Err(_)\n}\n\nfn main() {}\n",
    "fn owner(name: str) -> u32\n    fails String\n    needs Alloc\n{\n    if name.len > 3 { fail name.to_string() }\n    7\n}\n\ntest \"owners\" {\n    expect owner(\"nobody\") is Err(_)\n}\n\nfn main() {}\n",
), (
    "a head that changes around a closure an iterator is given",
    "fn pick(f: fn(i64) -> i64) -> Iter<i64> { for i in 0..3 { yield f(i) } }\n\nfn used(a: i64)\n    needs Out\n{\n    let f = |x: i64| x + a\n    var it = pick(f)\n    while it.next() is Some(x) { Out.print(\"{x} \") }\n}\n\nfn main()\n    needs Out\n{\n    used(3)\n}\n",
    "fn pick(f: fn(i64) -> i64) -> Iter<i64> { for i in 0..3 { yield f(i) } }\n\nfn used(a: i64)\n    needs Out\n    needs Out\n{\n    let f = |x: i64| x + a\n    var it = pick(f)\n    while it.next() is Some(x) { Out.print(\"{x} \") }\n}\n\nfn main()\n    needs Out\n{\n    used(3)\n}\n",
), (
    "a handler with another number behind a call of a closure",
    "struct Missing {\n    at: i64\n}\nservice Names {\n    fn name(at: i64) -> String\n        needs Alloc\n        fails Missing\n}\nstruct Fixed {}\nimpl Names for Fixed {\n    fn name(self, at: i64) -> String\n        needs Alloc\n        fails Missing\n    {\n        \"x\"\n    }\n}\nfn upto(n: i64) -> Iter<String>\n    needs Names, Alloc\n{\n    for i in 0..n {\n        yield Names.name(i) else { \"?\".to_string() }\n    }\n}\nstruct Row {\n    show: move fn(i64) -> String needs Alloc, Names fails Missing\n    maybe: Option<move fn(i64) -> i64>\n    many: Map<i64, move fn(i64) -> i64>\n}\nimpl Row {\n    fn shown(self, x: i64) -> String\n        needs Alloc, Names\n        fails Missing\n    {\n        (self.show)(x)?\n    }\n}\nfn both() -> move fn(i64) -> String needs Alloc, Names fails Missing\n    needs Alloc\n{\n    move |x| {\n        var s: String = \"\"\n        for n in upto(x) {\n        }\n        s\n    }\n}\nfn main()\n    needs Out\n{\n    provide Alloc = Heap {}\n    let row = Row { show: both(), maybe: Some(move |x| x * 2), many: Map.new() }\n    provide Names = Fixed {}\n    Out.println(\"{row.shown(1) else { \"missing\".to_string() }}\")\n}",
    "struct Missing {\n    at: i64\n}\nservice Names {\n    fn name(at: i64) -> String\n        needs Alloc\n        fails Missing\n}\nstruct Fixed {}\nimpl Names for Fixed {\n    fn name(self, at: i64) -> String\n        needs Alloc\n        fails Missing\n        fails Missing\n    {\n        \"x\"\n    }\n}\nfn upto(n: i64) -> Iter<String>\n    needs Names, Alloc\n{\n    for i in 0..n {\n        yield Names.name(i) else { \"?\".to_string() }\n    }\n}\nstruct Row {\n    show: move fn(i64) -> String needs Alloc, Names fails Missing\n    maybe: Option<move fn(i64) -> i64>\n    many: Map<i64, move fn(i64) -> i64>\n}\nimpl Row {\n    fn shown(self, x: i64) -> String\n        needs Alloc, Names\n        fails Missing\n    {\n        (self.show)(x)?\n    }\n}\nfn both() -> move fn(i64) -> String needs Alloc, Names fails Missing\n    needs Alloc\n{\n    move |x| {\n        var s: String = \"\"\n        for n in upto(x) {\n        }\n        s\n    }\n}\nfn main()\n    needs Out\n{\n    provide Alloc = Heap {}\n    let row = Row { show: both(), maybe: Some(move |x| x * 2), many: Map.new() }\n    provide Names = Fixed {}\n    Out.println(\"{row.shown(1) else { \"missing\".to_string() }}\")\n}",
), (
    "a macro shows a value whose type has its own `Debug` only now",
    "fn main() needs Out, Alloc { Out.println(early! {}) }\nmacro early(_input: Tokens) -> Code { let s = text(); quote { $s } }\nstruct Own { a: i32 }\nfn text() -> String\n    needs Alloc\n{\n    \"{Own { a: 1 }:?}\"\n}\n",
    "fn main() needs Out, Alloc { Out.println(early! {}) }\nmacro early(_input: Tokens) -> Code { let s = text(); quote { $s } }\nstruct Own { a: i32 }\nimpl Debug for Own { fn debug(self, mut out: Fmt) { out.write(\"own\") } }\nfn text() -> String\n    needs Alloc\n{\n    \"{Own { a: 1 }:?}\"\n}\n",
), (
    "a macro compares values whose type has its own `Eq` only now",
    "fn main() needs Out, Alloc { Out.println(early! {}) }\nmacro early(_input: Tokens) -> Code { let s = text(); quote { $s } }\nstruct Own { a: i32 }\nfn text() -> String\n    needs Alloc\n{\n    \"{Own { a: 1 } == Own { a: 2 }}\"\n}\n",
    "fn main() needs Out, Alloc { Out.println(early! {}) }\nmacro early(_input: Tokens) -> Code { let s = text(); quote { $s } }\nstruct Own { a: i32 }\nimpl Eq for Own { fn eq(self, _o: Own) -> bool { true } }\nfn text() -> String\n    needs Alloc\n{\n    \"{Own { a: 1 } == Own { a: 2 }}\"\n}\n",
), (
    "a macro compares imported variants that change places",
    "use Kind.{A, B}\nfn main() needs Out, Alloc { Out.println(early! {}) }\nmacro early(_input: Tokens) -> Code { let s = text(); quote { $s } }\n@derive(Eq, Ord)\nenum Kind { A, B }\nfn text() -> String\n    needs Alloc\n{\n    \"{A < B}\"\n}\n",
    "use Kind.{A, B}\nfn main() needs Out, Alloc { Out.println(early! {}) }\nmacro early(_input: Tokens) -> Code { let s = text(); quote { $s } }\n@derive(Eq, Ord)\nenum Kind { B, A }\nfn text() -> String\n    needs Alloc\n{\n    \"{A < B}\"\n}\n",
), (
    "a generator that a constant keeps and goes through loses its body",
    "use std.io.Out\nuse std.alloc.Heap\n\nfn three(n: u64) -> Iter<u64>\n    needs Alloc\n{\n    yield n\n    yield n + 1\n}\n\nfn deep(n: u64) -> u64 {\n    var s = 0\n    provide Alloc = Heap {}\n    var a = three(n)\n    s += a.next() else { 0 }\n    s\n}\n\nconst T: u64 = deep(3)\n\nfn at(i: u64) -> u64\n    requires i < 8\n{ i }\n\nfn below(n: u64) -> u64 {\n    let v: [u64; 8] = [1, 2, 3, 4, 5, 6, 7, 8]\n    v[at(T) as usize]\n}\n\nfn main() needs Out {\n    Out.println(\"{below(2)}\")\n}\n",
    "use std.io.Out\nuse std.alloc.Heap\n\nfn three(n: u64) -> Iter<u64>\n    needs Alloc\n\nfn deep(n: u64) -> u64 {\n    var s = 0\n    provide Alloc = Heap {}\n    var a = three(n)\n    s += a.next() else { 0 }\n    s\n}\n\nconst T: u64 = deep(3)\n\nfn at(i: u64) -> u64\n    requires i < 8\n{ i }\n\nfn below(n: u64) -> u64 {\n    let v: [u64; 8] = [1, 2, 3, 4, 5, 6, 7, 8]\n    v[at(T) as usize]\n}\n\nfn main() needs Out {\n    Out.println(\"{below(2)}\")\n}\n",
)];

fn fixed(dir: &Path, sources: &Sources, cache: &str) -> (Built, Sources) {
    let o = command(&COMPILER, dir, &["fix", "main.dream", cache]).env("DREAM_SHOW_EVERY_CRASH", "1").env("DREAM_COMPARES_ANSWERS", "1").output().unwrap();
    let texts = sources.iter().map(|(name, _)| (name.clone(), std::fs::read_to_string(dir.join(name)).unwrap())).collect();
    (Built { quick: false, code: o.status.code(), diagnostics: String::from_utf8(o.stderr).unwrap(), program: Some(o.stdout) }, texts)
}

#[test]
fn what_is_fixed_does_not_depend_on_the_last_state() {
    const SLIPS: [(&str, &str); 7] = [(" = ", " == "), ("let ", "let mut "), ("use std", "// use std"), ("var ", "let "), (") {", ") -> i64 {"), (".len", ".len()"), ("needs Out", "")];
    let number = |name: &str, d: usize| std::env::var(name).ok().map_or(d, |s| s.parse().unwrap());
    let (first, cases) = (number("DREAM_FUZZ_FROM", 0), number("DREAM_FUZZ", 40));
    let root = fresh(&format!("edits-fix-{first}"));
    let corpus = corpus_files();
    let changed = AtomicUsize::new(0);
    par_for(cases, 1, |case| {
        let seed = first + case;
        let mut r = Rng::new(seed as u64);
        let (kept, clean) = (root.join(format!("{seed}/kept")), root.join(format!("{seed}/clean")));
        let start = if seed % 3 == 0 { several_modules() } else { by_name(&corpus, seed) };
        for dir in [&kept, &clean] {
            std::fs::create_dir_all(dir).unwrap();
        }
        save(&kept, &start);
        build(&kept, MODES[2], "--cache=store", "program");
        for step in 0..6 {
            let mut sources = start.clone();
            for _ in 0..r.range(1, 2) {
                let file = r.below(sources.len());
                let (from, to) = SLIPS[r.below(SLIPS.len())];
                let places: Vec<usize> = sources[file].1.match_indices(from).map(|m| m.0).collect();
                if !places.is_empty() {
                    let at = places[r.below(places.len())];
                    sources[file].1.replace_range(at..at + from.len(), to);
                }
            }
            save(&kept, &sources);
            save(&clean, &sources);
            let (reused, whole) = (fixed(&kept, &sources, "--cache=store"), fixed(&clean, &sources, "--no-cache"));
            let told = |f: &(Built, Sources)| format!("{}{}{}", f.0.describe(), String::from_utf8_lossy(f.0.program.as_ref().unwrap()), f.1.iter().map(|(name, text)| format!("== {name}\n{text}")).collect::<String>());
            assert!(reused.0 == whole.0 && reused.1 == whole.1, "case {seed}, step {step}\nincremental: {}\nclean: {}", told(&reused), told(&whole));
            changed.fetch_add((whole.1 != sources) as usize, Ordering::Relaxed);
        }
        remove(&root.join(seed.to_string()));
    });
    let changed = changed.into_inner();
    assert!(changed * 12 > cases, "{changed} of {} were fixed", cases * 6);
    remove(&root);
}

#[test]
fn edits_that_once_differed_equal_clean_builds() {
    let root = fresh("edits-found");
    for (what, before, after) in FOUND_BY_FUZZING {
        let [before, after] = [before, after].map(|text| vec![("main.dream".to_owned(), text.to_owned())]);
        for sources in [&before, &after] {
            save(&root, sources);
            let look = |is_kept| seen_in_the_editor(|| command(&COMPILER, &root, &[]), &root, sources, is_kept, 0);
            let (clean, reused) = (look(false), look(true));
            assert!(reused == clean, "{what}, in an editor\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
        }
        for how in ITEM_MODES {
            save(&root, &before);
            build(&root, how, "--cache=store", "program");
            save(&root, &after);
            let mut compiler = command(&COMPILER, &root, &[]);
            compiler.env("DREAM_SHOW_EVERY_CRASH", "1").env("DREAM_COMPARES_ANSWERS", "1");
            let (clean, reused) = (build(&root, how, "--no-cache", "clean"), build_with(compiler, &root, how, "--cache=store", "program"));
            assert!(reused == clean, "{what}, {how:?}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
        }
        remove(&root.join("store"));
    }
    remove(&root);
}

fn asked_in_the_editor(dir: &Path, task: &str, text: &str, at: usize, is_kept: bool) -> String {
    let shown = Json::object([("path", (*dir.join("main.dream").to_string_lossy()).into()), ("text", text.into())]);
    let start = text[..at].rfind('\n').map_or(0, |n| n + 1);
    let position = Json::object([("line", (text[..at].matches('\n').count() as u32).into()), ("character", ((at - start) as u32).into())]);
    let job = Json::object([("task", task.into()), ("units", "utf-8".into()), ("documents", Json::List(vec![shown])), ("others", Json::List(vec![])), ("cache", is_kept.into()), ("position", position)]);
    String::from_utf8(ask_the_worker(command(&COMPILER, dir, &[]), &job).stdout).unwrap()
}

#[test]
fn a_test_with_cases_in_another_file_answers_no_question_about_what_was_edited() {
    let dir = fresh("edits-cases");
    let part = "@case(1, 2)\ntest \"small\"(a: u8, b: u8) {\n    assert a <= b || a > b\n}\n\npub fn same(b: bool) -> bool { b }\n";
    let before = "use part.same\n\nfn main()\n    needs Out\n{\n    let b = same(true)\n    Out.println(\"a {b}\")\n}\n";
    let after = before.replace("a {", "one {");
    save(&dir, &vec![("part.dream".into(), part.into()), ("main.dream".into(), before.into())]);
    asked_in_the_editor(&dir, "analyze", before, 0, true);
    wait_for_new_states(&dir);
    let at = after.find("true").unwrap() + "true".len();
    let answers = [true, false].map(|is_kept| asked_in_the_editor(&dir, "hover", &after, at, is_kept));
    assert!(answers.iter().all(|a| a.contains("true: bool")), "{answers:?}");
    remove(&dir);
}

#[test]
fn what_is_gone_answers_no_question_of_the_editor() {
    let dir = fresh("edits-gone-names");
    let before = "struct Line {\n    of: i64\n}\n\nfn main()\n    needs Out\n{\n    let l = Line { of: 2 }\n    Out.println(\"{l.of}\")\n}\n";
    let after = "trait Shape {\n    fn area(self) -> i64\n}\nstruct Square { a: i64 }\nimpl Shape for Square {\n    fn area(self) -> i64 { self.a * self.a }\n}\n\nfn main()\n    needs Out\n{\n    Out.println(\"{Square { a: 2 }.area()}\")\n}\n";
    let path = dir.join("main.dream");
    let ask = |task: &str, text: &str, at: usize, is_kept: bool| asked_in_the_editor(&dir, task, text, at, is_kept);
    std::fs::write(&path, before).unwrap();
    ask("analyze", before, 0, true);
    wait_for_new_states(&dir);
    std::fs::write(&path, after).unwrap();
    let words = words(after);
    par_for(words.len(), 1, |i| {
        for task in ["hover", "definition", "references", "highlight"] {
            let at = words[i].1;
            assert_eq!(ask(task, after, at, true), ask(task, after, at, false), "{task} behind `{}`", &after[..at]);
        }
    });
    remove(&dir);
}

#[test]
fn edits_of_files_that_once_differed_equal_clean_builds() {
    let root = fresh("edits-found-files");
    let made = "macro also(args: Tokens, item: Item) -> Code {\n    let given = item.arguments\n    let receiver = quote { self.$(Code.ident(item.name)) }\n    let copy = item.with_name(args[0].text).without_attr(\"also\").with_body(quote { $receiver($given) })\n    quote { $copy }\n}\nstruct Point { x: i64 }\nimpl Point {\n    @also(right_of)\n    fn moved(self, by: i64) -> i64 { self.x +% by }\n}\nfn main() {}\n";
    let length = format!("use units.Length\n{}", made.replace("x: i64 }", "x: Length }").replace("self.x +% by", "by"));
    let ghost = "ghost fn more(n: u32) -> bool { n > 0 }\n";
    let given = "use memory.given\n\nfn main()\n    needs Out\n{\n    Out.println(\"a\")\n}\n";
    let passed = "use part.given\n\nmacro named(input: Tokens) -> Code { quote { fn all() -> i64 $input } }\n\nnamed! {\n    {\n        fn mine() -> i64 { given(1) as i64 }\n        mine()\n    }\n}\n\nfn main()\n    needs Out\n{\n    Out.println(\"{all()}\")\n}\n";
    let either = "use one.{Runs}\nuse two.{Walks}\n\nstruct Dog {}\nstruct Own { a: Dog.Way }\n\nfn main() {}\n";
    let asked = "use one.{Kind}\nuse two.{Token}\n\nfn main() { let kind = Folder }\n";
    let closing = "use one.a\nuse std.alloc.Heap\n\nenum Bad { No }\n\nfn faults(k: usize) -> usize\n    fails Bad\n{\n    if k == 3 { fail Bad.No }\n    k\n}\n\nfn list(n: usize) -> Vec<u8>\n    needs Alloc\n{\n    var v: Vec<u8> = []\n    for i in 0..n { v.push(i as u8) }\n    v\n}\n\n@noinline\nfn eats(move v: Vec<u8>) -> usize { v.len }\n\nfn used(n: usize, k: usize) -> usize\n    needs Alloc\n{\n    let x = list(n)\n    a(|| eats(move x), faults(k) catch { _ => return 78 })\n}\n\nfn main()\n    needs Out\n{\n    provide Alloc = Heap {}\n    var all = 0usize\n    for n in 20..22usize { for k in 0..9usize { all += used(n, k) } }\n    Out.println(\"{all}\")\n}\n";
    let begins = "pub fn a(f: once fn() -> usize, k: usize) -> usize { if k > 5 { f() } else { f() + 2 } }\n";
    let asks = "use std.macros.{Code, Item, Module, Tokens}\n\npub macro told(input: Tokens) -> Code {\n    var s: String = \"\"\n    for i in Module.here().items() { s.push_str(\"{i.name} \") }\n    Code.str(s)\n}\n\npub macro hidden(args: Tokens, item: Item) -> Item {\n    let n = Module.here().items().len\n    if n > 100000 { item.beside(quote { fn never() {} }) } else { item }\n}\n\npub macro noted(args: Tokens, item: Item) -> Item {\n    let name = Code.ident(\"NOTED_{item.name}\")\n    item.beside(quote { const $name: u32 = 7 })\n}\n\npub macro counted(args: Tokens, item: Item) -> Item {\n    var n = 0\n    for i in Module.here().items() { n += i.params.len }\n    item\n}\n";
    let shown = "use asks.{hidden, noted, told}\nuse side\n\n@hidden\n@noted\nfn both(n: u32) -> u32 { n ^ 1 }\n\nfn main()\n    needs Out\n{\n    Out.println(\"{Asks { a: 1 }.get()} {Asks { a: 1 }.text()}\")\n}\n\nstruct Asks { a: u32 }\nimpl Asks {\n    pub fn get(self) -> u32 { self.a +% 10 }\n    pub fn text(self) -> str { told! { params } }\n}\n";
    let own = "\nstruct Own { a: u32 }\n@counted\nimpl Own {\n    pub fn get(self) -> u32 { self.a +% 3 }\n    pub fn text(self) -> str { \"own\" }\n}\n";
    let nothing = "fn main() {}\n";
    let found: [(&str, Vec<(&str, String)>, Vec<(&str, String)>); 12] = [
        ("the only trusted module is no longer imported", vec![("main.dream", given.into()), ("memory.dream", "@trusted\npub fn given() -> u32 { 4 }\n".into())], vec![("main.dream", given.replace("use memory.given\n", "")), ("memory.dream", "@trusted\npub fn given() -> u32 { 4 }\n".into())]),
        ("a proof file declares `main`", vec![("main.dream", "fn one() {}\n".into()), ("main.proof.dream", ghost.into())], vec![("main.dream", "fn one() {}\n".into()), ("main.proof.dream", format!("{ghost}\nghost fn main() {{}}\n"))]),
        (
            "the type of a method that a macro made has a field whose type changes in another file",
            vec![("main.dream", length.clone()), ("units.dream", "pub struct Length { v: i64 }\n".into())],
            vec![("main.dream", length), ("units.dream", "pub struct Length { v: i64, w: i64 = 0 }\n".into())],
        ),
        (
            "a comment that never ends hides a broken function",
            vec![("main.dream", "use order.{newest, find}\n".into()), ("order.dream", "pub fn find(key: u32) *> u32\n".into())],
            vec![("main.dream", "use order.{newest, find}\n".into()), ("order.dream", "/* 1\npub fn find(key: u32) *> u32\n".into())],
        ),
        (
            "two imports change places, both files have errors",
            vec![("main.dream", "use one.{a}\nuse two.{b}\n\nfn main() {}\n".into()), ("one.dream", "pub fn a() { nothing_1() }\n".into()), ("two.dream", "pub fn b() { nothing_2() }\n".into())],
            vec![("main.dream", "use two.{b}\nuse one.{a}\n\nfn main() {}\n".into()), ("one.dream", "pub fn a() { nothing_1() }\n".into()), ("two.dream", "pub fn b() { nothing_2() }\n".into())],
        ),
        (
            "a hint names two enums and one of them has one more variant",
            vec![("main.dream", asked.into()), ("one.dream", "pub enum Kind { Folder, File }\n".into()), ("two.dream", "pub enum Token { Folder, Word }\n".into())],
            vec![("main.dream", asked.into()), ("one.dream", "pub enum Kind { Folder, File, Link }\n".into()), ("two.dream", "pub enum Token { Folder, Word }\n".into())],
        ),
        (
            "a message names two traits and one of them has one more method",
            vec![("main.dream", either.into()), ("one.dream", "pub trait Runs { type Way }\n".into()), ("two.dream", "pub trait Walks { type Way }\n".into())],
            vec![("main.dream", either.into()), ("one.dream", "pub trait Runs {\n    type Way\n    fn more(self) {}\n}\n".into()), ("two.dream", "pub trait Walks { type Way }\n".into())],
        ),
        (
            "a function inside of what a macro was given calls another file",
            vec![("main.dream", passed.into()), ("part.dream", "pub fn given(n: u32) -> u32 { n }\n".into())],
            vec![("main.dream", passed.into()), ("part.dream", "pub fn given(n: u32) -> u8 { n as u8 +% 1 }\n".into())],
        ),
        (
            "a function in another file no longer calls the `once fn` in every case",
            vec![("main.dream", closing.into()), ("one.dream", begins.into())],
            vec![("main.dream", closing.into()), ("one.dream", begins.replace("f() + 2", "0"))],
        ),
        (
            "a method changes beside one whose macro lists the module, and in another file the import changes places",
            vec![("main.dream", shown.into()), ("side.dream", format!("use asks.counted\n{own}")), ("asks.dream", asks.into())],
            vec![("main.dream", shown.replace("% 10", "% 72")), ("side.dream", format!("{}\nuse asks.counted\n", own.replace("% 3", "% 1"))), ("asks.dream", asks.into())],
        ),
        (
            "the import of an attribute goes and a method below the attribute changes",
            vec![("main.dream", format!("use side\n\n{nothing}")), ("side.dream", format!("use asks.counted\n{own}")), ("asks.dream", asks.into())],
            vec![("main.dream", format!("use side\n\n{nothing}")), ("side.dream", own.replace("% 3", "% 1")), ("asks.dream", asks.into())],
        ),
        ("the type of a method that a macro made has one more field", vec![("main.dream", made.into())], vec![("main.dream", made.replace("x: i64 }", "x: i64, y: i64 }"))]),
    ];
    for (what, before, after) in found {
        let [before, after] = [before, after].map(|files| -> Sources { files.into_iter().map(|(name, text)| (name.to_owned(), text)).collect() });
        for how in ITEM_MODES {
            save(&root, &before);
            build(&root, how, "--cache=store", "program");
            save(&root, &after);
            let (clean, reused) = (build(&root, how, "--no-cache", "clean"), build(&root, how, "--cache=store", "program"));
            assert!(reused == clean, "{what}, {how:?}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
        }
        remove(&root);
        std::fs::create_dir_all(&root).unwrap();
    }
    remove(&root);
}

#[test]
fn what_macros_make_out_of_an_edited_item_is_seen_by_all_that_read_it() {
    let root = fresh("edits-seen-by-macros");
    let cases: [(&str, &str, [&str; 2]); 7] = [
        (
            "two answers for one place: beside a changed function, an impl is written with one more empty line",
            "use std.macros.{Code, Item, Module, Tokens}\n\npub macro besides(args: Tokens, item: Item) -> Item {\n    let n = Module.here().items().len\n    item.beside(quote { pub fn count_own() -> usize { $(Code.int(n as i64)) } pub struct BesideOwn { x: u32 } })\n}\n",
            ["use asks.besides\n\nfn over(n: u32) -> u32 { n }\n\nstruct Own { a: u32 }\n@besides\nimpl Own {\n    pub fn get(self) -> u32 { self.a +% 3 }\n    pub fn text(self) -> str { \"own\" }\n}\n\nfn near(n: u32) -> u32 { n }\n\nfn main()\n    needs Out\n{\n    Out.println(\"{count_own()} {near(3)} {over(1)} {BesideOwn { x: 1 }.x} {Own { a: 1 }.get()}\")\n}\n", "use asks.besides\n\nfn over(n: u32, by: u32 = 7) -> u32 { n +% by }\n\nstruct Own { a: u32 }\n@besides\nimpl Own {\n    pub fn get(self) -> u32 { self.a +% 3 }\n    pub fn text(self) -> str { \"own\" }\n\n}\n\nfn near(n: u32, by: u32 = 2) -> u32 { n +% by }\n\nfn main()\n    needs Out\n{\n    Out.println(\"{count_own()} {near(3)} {over(1)} {BesideOwn { x: 1 }.x} {Own { a: 1 }.get()}\")\n}\n"],
        ),
        (
            "an attribute that makes a function others list is given one more parameter",
            "use std.macros.{Code, Item, Module, Tokens}\n\npub macro makes(args: Tokens, item: Item) -> Item { item.beside(quote { @inline pub fn made($args) -> u32 { 1 } }) }\n\npub macro marked(input: Tokens) -> Code {\n    var s: String = \"\"\n    for i in Module.here().marked(\"inline\") { s.push_str(\"{i.name}/{i.params.len} \") }\n    Code.str(s)\n}\n",
            ["use asks.{makes, marked}\n\n@makes(a: u32)\nfn from(n: u32) -> u32 { n }\n\nfn main()\n    needs Out\n{\n    Out.println(\"{marked! {}} {from(3)}\")\n}\n", "use asks.{makes, marked}\n\n@makes(a: u32, b: u32)\nfn from(n: u32) -> u32 { n }\n\nfn main()\n    needs Out\n{\n    Out.println(\"{marked! {}} {from(3)}\")\n}\n"],
        ),
        (
            "a type made by one macro is read by a call that another macro makes",
            "use std.macros.{Code, Item, Module, Tokens, Type}\n\npub macro makes(args: Tokens, item: Item) -> Item { item.beside(quote { pub struct Made { $args } }) }\n\npub macro noted(args: Tokens, item: Item) -> Item {\n    var s: String = \"\"\n    for p in item.params { if p.ty is Some(t) { for f in t.fields { s.push_str(\"{f.name} \") } } }\n    let text = Code.str(s)\n    let name = Code.ident(\"NOTED_{item.name}\")\n    item.beside(quote { const $name: str = $text })\n}\n\npub macro again(args: Tokens, item: Item) -> Item { item.beside(quote { @noted fn more(n: u32, s: Made) -> u32 { n } }) }\n",
            ["use asks.{again, makes, noted}\n\n@makes(a: u32)\nfn from(n: u32) -> u32 { n }\n\n@again\nfn typed(n: u32) -> u32 { n }\n\nfn main()\n    needs Out\n{\n    Out.println(\"{NOTED_more} {from(3)}\")\n}\n", "use asks.{again, makes, noted}\n\n@makes(a: u32, b: u32)\nfn from(n: u32) -> u32 { n }\n\n@again\nfn typed(n: u32) -> u32 { n }\n\nfn main()\n    needs Out\n{\n    Out.println(\"{NOTED_more} {from(3)}\")\n}\n"],
        ),
        (
            "what a macro makes from the body of its item has one more parameter",
            "use std.macros.{Code, Item, Module, Tokens}\n\npub macro makes(args: Tokens, item: Item) -> Item {\n    var n = 0\n    if item.body is Some(b) { n = \"{b}\".len }\n    if n > 8 { item.beside(quote { @inline pub fn made(a: u32, b: u32) -> u32 { 1 } }) } else { item.beside(quote { @inline pub fn made(a: u32) -> u32 { 1 } }) }\n}\n\npub macro marked(input: Tokens) -> Code {\n    var s: String = \"\"\n    for i in Module.here().marked(\"inline\") { s.push_str(\"{i.name}/{i.params.len} \") }\n    Code.str(s)\n}\n",
            ["use asks.{makes, marked}\n\n@makes\nfn from(n: u32) -> u32 { n }\n\nfn main()\n    needs Out\n{\n    Out.println(\"{marked! {}} {from(3)}\")\n}\n", "use asks.{makes, marked}\n\n@makes\nfn from(n: u32) -> u32 { n +% 1 +% 2 }\n\nfn main()\n    needs Out\n{\n    Out.println(\"{marked! {}} {from(3)}\")\n}\n"],
        ),
        (
            "what a macro makes from the body of its item is a type with one more field",
            "use std.macros.{Code, Item, Module, Tokens, Type}\n\npub macro makes(args: Tokens, item: Item) -> Item {\n    var n = 0\n    if item.body is Some(b) { n = \"{b}\".len }\n    if n > 8 { item.beside(quote { pub struct Made { a: u32, b: u32 } }) } else { item.beside(quote { pub struct Made { a: u32 } }) }\n}\n\npub macro noted(args: Tokens, item: Item) -> Item {\n    var s: String = \"\"\n    for p in item.params { if p.ty is Some(t) { for f in t.fields { s.push_str(\"{f.name} \") } } }\n    let text = Code.str(s)\n    let name = Code.ident(\"NOTED_{item.name}\")\n    item.beside(quote { const $name: str = $text })\n}\n\npub macro again(args: Tokens, item: Item) -> Item { item.beside(quote { @noted fn more(n: u32, s: Made) -> u32 { n } }) }\n",
            ["use asks.{again, makes, noted}\n\n@makes\nfn from(n: u32) -> u32 { n }\n\n@again\nfn typed(n: u32) -> u32 { n }\n\nfn main()\n    needs Out\n{\n    Out.println(\"{NOTED_more} {from(3)}\")\n}\n", "use asks.{again, makes, noted}\n\n@makes\nfn from(n: u32) -> u32 { n +% 1 +% 2 }\n\n@again\nfn typed(n: u32) -> u32 { n }\n\nfn main()\n    needs Out\n{\n    Out.println(\"{NOTED_more} {from(3)}\")\n}\n"],
        ),
        (
            "what a macro makes from the body of its item is read, and only a number in it changes",
            "use std.macros.{Code, Item, Module, Tokens}\n\npub macro makes(args: Tokens, item: Item) -> Item {\n    var n = 0\n    if item.body is Some(b) { n = \"{b}\".len }\n    item.beside(quote { @inline pub fn made(a: u32) -> u32 { a +% $(Code.int(n as i64)) } })\n}\n\npub macro marked(input: Tokens) -> Code {\n    var s: String = \"\"\n    for i in Module.here().marked(\"inline\") { if i.body is Some(b) { s.push_str(\"{i.name} {b}\") } }\n    Code.str(s)\n}\n",
            ["use asks.{makes, marked}\n\n@makes\nfn from(n: u32) -> u32 { n }\n\nfn main()\n    needs Out\n{\n    Out.println(\"{marked! {}} {from(3)}\")\n}\n", "use asks.{makes, marked}\n\n@makes\nfn from(n: u32) -> u32 { n +% 1 +% 2 }\n\nfn main()\n    needs Out\n{\n    Out.println(\"{marked! {}} {from(3)}\")\n}\n"],
        ),
        (
            "a macro makes a type where a name meant one of std",
            "use std.macros.{Code, Item, Module, Tokens, Type}\n\npub macro makes(args: Tokens, item: Item) -> Item {\n    var n = 0\n    if item.body is Some(b) { n = \"{b}\".len }\n    if n > 8 { item.beside(quote { pub struct Ordering { a: u32, b: u32 } }) } else { item.beside(quote { pub fn other() {} }) }\n}\n\npub macro noted(args: Tokens, item: Item) -> Item {\n    var s: String = \"\"\n    for p in item.params { if p.ty is Some(t) { for f in t.fields { s.push_str(\"{f.name} \") } } }\n    let text = Code.str(s)\n    let name = Code.ident(\"NOTED_{item.name}\")\n    item.beside(quote { const $name: str = $text })\n}\n\npub macro again(args: Tokens, item: Item) -> Item { item.beside(quote { @noted fn more(n: u32, s: Ordering) -> u32 { n } }) }\n",
            ["use asks.{again, makes, noted}\n\n@makes\nfn from(n: u32) -> u32 { n }\n\n@again\nfn typed(n: u32) -> u32 { n }\n\nfn main()\n    needs Out\n{\n    Out.println(\"{NOTED_more} {from(3)}\")\n}\n", "use asks.{again, makes, noted}\n\n@makes\nfn from(n: u32) -> u32 { n +% 1 +% 2 }\n\n@again\nfn typed(n: u32) -> u32 { n }\n\nfn main()\n    needs Out\n{\n    Out.println(\"{NOTED_more} {from(3)}\")\n}\n"],
        ),
    ];
    for (what, asks, texts) in cases {
        for how in [MODES[0], &["build", "-O"], MODES[2]] {
            let program = |text: &str| -> Sources { vec![("main.dream".into(), text.to_owned()), ("asks.dream".into(), asks.to_owned())] };
            save(&root, &program(texts[0]));
            build(&root, how, "--cache=store", "program");
            wait_until_nobody_writes(&root.join("store"));
            save(&root, &program(texts[1]));
            let (clean, reused) = (build(&root, how, "--no-cache", "clean"), build(&root, how, "--cache=store", "program"));
            assert!(clean.code == Some(0), "{what}, {how:?}: {}", clean.describe());
            assert!(reused == clean, "{what}, {how:?}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
        }
        remove(&root);
        std::fs::create_dir_all(&root).unwrap();
    }
    remove(&root);
}

#[test]
fn what_a_name_in_the_code_of_a_macro_means_is_seen_where_the_macro_is_called() {
    let quoted = "pub macro limits(input: Tokens) -> Code {\n    quote {\n        fn limit() -> u32 { MOST }\n        pub fn more() -> u32 { grow(limit()) + (Held { n: 1 }).worth() }\n    }\n}\n";
    let shapes = |n: u32| format!("pub const MOST: u32 = {n}\n\npub fn grow(n: u32) -> u32 {{ n +% {n} }}\n\npub struct Held {{ n: u32 }}\n\nimpl Held {{ pub fn worth(self) -> u32 {{ self.n +% {n} }} }}\n");
    let program = |home: &str, own: &str, call: &str| -> Sources {
        let files = [
            ("main.dream", "use made\n\nfn main()\n    needs Out\n{\n    Out.println(\"{made.more()}\")\n}\n".to_owned()),
            ("made.dream", format!("use making.limits\n{call}\nlimits! {{}}\n\npub fn beside(n: u32) -> u32 {{ n }}\n")),
            ("making.dream", format!("use std.macros.{{Code, Tokens}}\n{home}\n{own}{quoted}")),
            ("shapes.dream", shapes(8)),
            ("others.dream", shapes(30)),
        ];
        files.into_iter().map(|(name, text)| (name.to_owned(), text)).collect()
    };
    let through = |home: &str| -> Sources {
        let mut all = program("use helping.told\n", "", "");
        all[2].1 = "use std.macros.{Code, Tokens}\nuse helping.told\n\npub macro limits(input: Tokens) -> Code { quote { pub fn more() -> u32 { $(told()) } } }\n".to_owned();
        all.push(("helping.dream".to_owned(), format!("use std.macros.Code\n{home}\n\npub comptime fn told() -> Code {{ quote {{ grow(MOST) }} }}\n")));
        all
    };
    const ALL: &str = "use shapes.{Held, MOST, grow}\n";
    let cases: Vec<(&str, [Sources; 2])> = vec![
        ("a constant is no longer imported", [program(ALL, "", ""), program("use shapes.{Held, grow}\n", "", "")]),
        ("a function is no longer imported", [program(ALL, "", ""), program("use shapes.{Held, MOST}\n", "", "")]),
        ("a type is no longer imported", [program(ALL, "", ""), program("use shapes.{MOST, grow}\n", "", "")]),
        ("a constant comes from elsewhere", [program(ALL, "", ""), program("use shapes.{Held, grow}\nuse others.MOST\n", "", "")]),
        ("a function comes from elsewhere", [program(ALL, "", ""), program("use shapes.{Held, MOST}\nuse others.grow\n", "", "")]),
        ("a type comes from elsewhere", [program(ALL, "", ""), program("use shapes.{MOST, grow}\nuse others.Held\n", "", "")]),
        ("all come from elsewhere", [program(ALL, "", ""), program("use others.{Held, MOST, grow}\n", "", "")]),
        ("a constant stands beside the macro now", [program(ALL, "", ""), program("use shapes.{Held, grow}\n", "pub const MOST: u32 = 50\n\n", "")]),
        ("a constant beside the macro is imported now", [program("use shapes.{Held, grow}\n", "pub const MOST: u32 = 50\n\n", ""), program(ALL, "", "")]),
        ("a function beside the macro is imported now", [program("use shapes.{Held, MOST}\n", "pub fn grow(n: u32) -> u32 { n }\n\n", ""), program(ALL, "", "")]),
        ("the caller imports the same constant", [program(ALL, "", "use shapes.MOST\n"), program("use shapes.{Held, grow}\nuse others.MOST\n", "", "use shapes.MOST\n")]),
        ("the caller imports another one", [program(ALL, "", "use shapes.MOST\n"), program(ALL, "", "use others.MOST\n")]),
        ("a name in what a helper of the macro quotes", [through("use shapes.{MOST, grow}\n"), through("use shapes.grow\nuse others.MOST\n")]),
        ("a name in what a helper of the macro quotes is gone", [through("use shapes.{MOST, grow}\n"), through("use shapes.grow\n")]),
    ];
    let run = |at: usize| {
        let (what, [before, after]) = &cases[at];
        for how in [MODES[0], &["build", "-O"], MODES[2]] {
            let root = fresh(&format!("edits-homes-{at}-{}", how.join("-").replace("--", "")));
            save(&root, before);
            let first = build(&root, how, "--cache=store", "program");
            wait_until_nobody_writes(&root.join("store"));
            save(&root, after);
            let (clean, reused) = (build(&root, how, "--no-cache", "clean"), build(&root, how, "--cache=store", "program"));
            assert!(first.code == Some(0), "{what}, {how:?}: {}", first.describe());
            assert!(reused == clean, "{what}, {how:?}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            remove(&root);
        }
    };
    let run = &run;
    std::thread::scope(|s| (0..cases.len()).for_each(|at| _ = s.spawn(move || run(at))));
}

#[test]
fn a_length_that_is_computed_changes_with_all_it_is_computed_from() {
    let main = |length: &str| format!("fn main()\n    needs Out\n{{\n    let xs = [0u8; {length}]\n    // same\n    Out.println(\"{{xs.len}}\")\n}}\n");
    let own = |first: &str| vec![("main.dream".to_owned(), first.to_owned() + &main("long(9)"))];
    let with_macros = |first: &str| {
        let asks = "use std.macros.{Code, Item, Tokens}\n\npub macro beside(args: Tokens, item: Item) -> Item {\n    var n = 0\n    if item.body is Some(b) { n = \"{b}\".len }\n    item.beside(quote { pub fn made(n: usize) -> usize { n % 2 + $(Code.int(n as i64)) } })\n}\n\npub macro kept(args: Tokens, item: Item) -> Item { item }\n";
        vec![("main.dream".to_owned(), "use asks.{beside, kept}\n\n".to_owned() + first + &main("long(9)")), ("asks.dream".to_owned(), asks.to_owned())]
    };
    let cases: Vec<(&str, usize, [Sources; 2])> = vec![
        ("a body", 4, ["1", "2"].map(|n| own(&format!("fn long(n: usize) -> usize {{ if n < 2 {{ 1 }} else {{ long(n / 2) + {n} }} }}\n\n")))),
        ("a body it calls", 10, ["1", "2"].map(|n| own(&format!("fn more(n: usize) -> usize {{ n + {n} }}\n\nfn long(n: usize) -> usize {{ more(n) }}\n\n")))),
        ("a body and one more function", 10, ["", "fn other() -> usize { 3 }\n\n"].map(|more| own(&format!("{more}fn long(n: usize) -> usize {{ n + {} }}\n\n", more.len() + 1)))),
        ("a method", 10, ["1", "2"].map(|n| own(&format!("struct Room {{ n: usize }}\nimpl Room {{\n    fn size(self) -> usize {{ self.n + {n} }}\n}}\n\nfn long(n: usize) -> usize {{ Room {{ n }}.size() }}\n\n")))),
        ("a method and one more", 10, ["", "    fn other(self) -> usize { 3 }\n"].map(|more| own(&format!("struct Room {{ n: usize }}\nimpl Room {{\n{more}    fn size(self) -> usize {{ self.n + {} }}\n}}\n\nfn long(n: usize) -> usize {{ Room {{ n }}.size() }}\n\n", more.len() + 1)))),
        ("a constant", 10, ["1", "2"].map(|n| own(&format!("const MORE: usize = {n}\n\nfn long(n: usize) -> usize {{ n + MORE }}\n\n")))),
        ("a function where one of std was meant", 9, ["", "fn max(a: usize, b: usize) -> usize { a + b }\n\n"].map(|more| own(&format!("{more}fn long(n: usize) -> usize {{ max(n, 4) }}\n\n")))),
        ("a body behind a macro", 10, ["1", "2"].map(|n| with_macros(&format!("@kept\nfn long(n: usize) -> usize {{ n + {n} }}\n\n")))),
        ("a method behind a macro", 10, ["1", "2"].map(|n| with_macros(&format!("struct Room {{ n: usize }}\n@kept\nimpl Room {{\n    fn size(self) -> usize {{ self.n + {n} }}\n    fn other(self) -> usize {{ 3 }}\n}}\n\nfn long(n: usize) -> usize {{ Room {{ n }}.size() }}\n\n")))),
        ("what a macro makes", 6, ["n", "n + 1 + 2"].map(|body| with_macros(&format!("@beside\nfn from(n: usize) -> usize {{ {body} }}\n\nfn long(n: usize) -> usize {{ made(n) }}\n\n")))),
    ];
    let run = |(at, how): (usize, usize)| {
        let (what, length, texts) = &cases[at];
        let how: &[&str] = [MODES[0], &["build", "-O"], MODES[2]][how];
        let is_check = how == MODES[2];
        let [before, after] = &texts.clone().map(|mut t| {
            t[0].1 = t[0].1.replace("// same", &if is_check { format!("let same: [u8; {length}] = xs") } else { String::new() });
            t
        });
        let root = fresh(&format!("edits-lengths-{at}-{}", how.join("-").replace("--", "")));
        save(&root, before);
        let first = build(&root, how, "--cache=store", "program");
        wait_until_nobody_writes(&root.join("store"));
        save(&root, after);
        let (clean, reused) = (build(&root, how, "--no-cache", "clean"), build(&root, how, "--cache=store", "program"));
        assert!(first.code == Some(0) && clean.code == Some(is_check as i32) && first != clean, "{what}, {how:?}: {}{}", first.describe(), clean.describe());
        assert!(reused == clean, "{what}, {how:?}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
        remove(&root);
    };
    let run = &run;
    std::thread::scope(|s| (0..cases.len()).for_each(|at| _ = s.spawn(move || (0..3).for_each(|how| run((at, how))))));
}

#[test]
fn errors_in_the_code_of_a_macro_do_not_start_over() {
    let dir = fresh("edits-macro-errors");
    let text = "macro steps(args: Tokens) -> Code {\n    let name = args[0]\n    quote {\n        fn step_0(x: $name) -> i64 { x.two() }\n        fn step_1(x: $name) -> i64 { x.one() }\n        fn step_2(x: $name) -> i64 { step_0(x) + x.one() }\n        fn step_3(x: $name) -> i64 { x.one() }\n        fn step_4(x: $name) -> i64 { step_0(x) + x.one() }\n        fn step_5(x: $name) -> i64 { x.one() }\n        fn step_6(x: $name) -> i64 { step_0(x) + x.one() }\n    }\n}\n\nstruct Thing { a: i64 }\n\nsteps! { Thing }\n\nfn other() -> i64 { 1 }\n\nfn main() {}\n";
    for how in [MODES[0], MODES[2]] {
        for n in 1..5 {
            save(&dir, &vec![("main.dream".into(), text.replace("{ 1 }", &format!("{{ {n} }}")))]);
            let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build(&dir, how, "--cache=store", "program"));
            assert!(reused == clean && clean.code == Some(1), "{how:?}, step {n}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            assert!(reused.quick || n < 3, "{how:?}, step {n}: everything was compiled again");
        }
    }
    remove(&dir);
}

#[test]
fn a_damaged_state_is_not_used() {
    let dir = fresh("edits-state");
    let mut r = Rng::new(5);
    for round in 0..60 {
        save(&dir, &vec![("main.dream".into(), LIVELY.to_owned())]);
        build(&dir, MODES[0], "--cache=store", "program");
        wait_for_new_states(&dir);
        wait_until_nobody_writes(&dir.join("store"));
        let states: Vec<PathBuf> = std::fs::read_dir(dir.join("store")).unwrap().map(|e| e.unwrap().path()).filter(|p| p.file_name().unwrap().to_str().unwrap().starts_with("state-")).collect();
        assert!(!states.is_empty());
        for state in states {
            let mut bytes = read_when_written(&state);
            let len = bytes.len();
            match round % 6 {
                0 => bytes.truncate(r.below(bytes.len())),
                1 => bytes.truncate(r.below(200)),
                2 => (0..r.range(1, 9)).for_each(|_| bytes[r.below(64)] ^= 1 << r.below(8)),
                3 => (0..r.range(1, 9)).for_each(|_| bytes[r.below(len)] ^= 1 << r.below(8)),
                4 => (0..len / 100).for_each(|_| bytes[r.below(len)] ^= 1 << r.below(8)),
                _ => bytes.clear(),
            }
            std::fs::write(&state, bytes).unwrap();
        }
        save(&dir, &vec![("main.dream".into(), LIVELY.replace("x *% 3", &format!("x *% {}", round + 5)))]);
        let clean = build(&dir, MODES[0], "--no-cache", "clean");
        let reused = build(&dir, MODES[0], "--cache=store", "program");
        assert!(reused == clean && clean.code == Some(0), "round {round}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
        assert!(!reused.quick || round % 6 == 3, "round {round}");
    }
    remove(&dir);
}

const PRETENDED_EDITS: usize = 2;
const WHICH_BODY: usize = 8;

fn read_ahead(state: &[u8]) -> (std::ops::Range<usize>, usize) {
    const FACTS_OF_THE_STATE: usize = 104;
    let [kept, changed, near, stamps] = [0, 1, 3, 14].map(|i| u64::from_le_bytes(state[FACTS_OF_THE_STATE + i * 8..][..8].try_into().unwrap()) as usize);
    let end = state.len() - stamps;
    let len = (kept + changed).div_ceil(8);
    assert_eq!(end - near, (PRETENDED_EDITS + 1) * len + WHICH_BODY, "the end of a state says what to load ahead");
    (near..end, len)
}

fn read_when_written(state: &Path) -> Vec<u8> {
    let mut file = std::fs::File::open(state).unwrap();
    file.lock_shared().unwrap();
    let mut bytes = vec![];
    std::io::Read::read_to_end(&mut file, &mut bytes).unwrap();
    bytes
}

fn load_nothing_ahead(state: &Path) {
    const IS_NOTED_AFTER_THE_STATE_IS_READY: bool = cfg!(target_os = "linux");
    const LONGEST_FOR_THE_NOTES: Duration = Duration::from_secs(120);
    let start = std::time::Instant::now();
    let (mut bytes, near) = loop {
        let bytes = read_when_written(state);
        let (near, len) = read_ahead(&bytes);
        let is_noted = bytes[near.clone()].chunks(len).take(PRETENDED_EDITS).all(|edit| edit.iter().any(|b| *b != 0));
        if is_noted || !IS_NOTED_AFTER_THE_STATE_IS_READY || start.elapsed() > LONGEST_FOR_THE_NOTES {
            break (bytes, near);
        }
        std::thread::sleep(Duration::from_millis(5));
    };
    bytes[near].fill(0);
    write_when_free(state, &bytes);
}

fn blocks_missed_lately(state: &Path) -> u32 {
    let bytes = read_when_written(state);
    let (near, len) = read_ahead(&bytes);
    bytes[near][PRETENDED_EDITS * len + WHICH_BODY..].iter().map(|b| b.count_ones()).sum()
}

#[test]
fn a_state_that_is_read_piece_by_piece_gives_the_same_program() {
    const CASES: usize = 16;
    let root = fresh("edits-pieces");
    let source = std::fs::read_to_string(repository().join("tests/run/texts_in_order.dream")).unwrap();
    let changes = [("d.roll(4) != 0", "d.roll(1000) != 0"), ("*% 10", "+% 10"), ("[0usize, 65400", "[0usize, 400"), ("struct Dice", "const FIRST: u32 = 1\n\nstruct Dice")];
    let long_ago = std::time::SystemTime::now() - Duration::from_secs(3600);
    par_for(CASES, 1, |case| {
        let dir = root.join(case.to_string());
        std::fs::create_dir_all(&dir).unwrap();
        let save = |text: String| {
            save(&dir, &vec![("main.dream".into(), text)]);
            std::fs::File::options().write(true).open(dir.join("main.dream")).unwrap().set_modified(long_ago).unwrap();
        };
        let changed = changes.iter().enumerate().filter(|(i, _)| case == 0 || case >> i & 1 != 0).fold(source.clone(), |text, (_, (from, to))| {
            assert!(text.contains(from), "{from}");
            text.replace(from, to)
        });
        save(source.clone());
        build(&dir, MODES[0], "--cache=store", "program");
        wait_for_new_states(&dir);
        wait_until_nobody_writes(&dir.join("store"));
        let states: Vec<PathBuf> = std::fs::read_dir(dir.join("store")).unwrap().map(|e| e.unwrap().path()).filter(|p| p.file_name().unwrap().to_str().unwrap().starts_with("state-")).collect();
        assert_eq!(states.len(), 1, "{states:?}");
        load_nothing_ahead(&states[0]);
        let after_each = [changed.clone(), changed.replace("fn main", "fn unused() {}\n\nfn main"), changed].map(|text| {
            save(text);
            let clean = build(&dir, MODES[0], "--no-cache", "clean");
            let reused = build(&dir, MODES[0], "--cache=store", "program");
            assert!(reused == clean && clean.code == Some(0), "case {case}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            assert!(reused.quick, "case {case}");
            blocks_missed_lately(&states[0])
        });
        let is_one_body = matches!(case, 1 | 2 | 4);
        if is_one_body && dream_base::kept::reads_in_parts() {
            assert!(after_each[0] > 0, "case {case}: {after_each:?}");
        }
    });
    remove(&root);
}

fn a_workspace() -> Sources {
    let mut sources = vec![];
    for (file, text) in several_modules() {
        let name = file.trim_end_matches(".dream");
        if name == "main" {
            sources.push(("apps/whole/main.dream".into(), text));
            continue;
        }
        sources.push((format!("packages/{name}/src/{file}"), text));
        sources.push((format!("packages/{name}/dream.toml"), format!("[package]\nname = \"{name}\"\nversion = \"1.0.0\"\n")));
    }
    sources.push(("apps/small/src/main.dream".into(), "use order.{Version, newest}\nuse part.of_seven\nuse level\n\nfn main()\n    needs Out\n{\n    let v = newest(Version { major: of_seven(9), minor: 1 }, Version { major: 3, minor: 4 })\n    Out.println(\"{v.major} {level.of(v.minor)}\")\n}\n".into()));
    sources.push(("apps/small/src/part.dream".into(), "pub fn of_seven(n: u32) -> u32\n    ensures result < 7\n{\n    n % 7\n}\n\ntest \"a part of seven\" {\n    for n in 0u32..20 { assert of_seven(n) == n - n / 7 * 7 }\n}\n".into()));
    sources.push(("packages/level/src/level.dream".into(), "use tables.square_of\n\npub trait Level {\n    fn level(self) -> u32\n}\nimpl Level for u32 {\n    fn level(self) -> u32 { self / 2 }\n}\npub fn of<T: Level>(x: T) -> u32 { x.level() }\n\nfn both(n: u32) -> u32 { of(n) }\n\ntest \"levels\" {\n    for n in 0u32..9 { assert both(n) <= n }\n    assert square_of(3) == 9\n}\n".into()));
    sources.push(("packages/level/dream.toml".into(), "[package]\nname = \"level\"\nversion = \"1.0.0\"\n".into()));
    sources.push((ROOT.into(), "[workspace]\nmembers = [\"packages\", \"apps\"]\n".into()));
    sources
}

fn edit_workspace(r: &mut Rng, sources: &mut Sources) {
    const NEW_IMPL: &str = "use level.Level\n\npub struct Own_# {\n    n: u32\n}\nimpl Level for Own_# {\n    fn level(self) -> u32 { self.n % 3 }\n}\ntest \"own #\" {\n    for n in 0u32..9 { assert level.of(Own_# { n }) < 3 }\n}\n";
    match r.below(12) {
        0 => {
            let place = ["apps/whole/main.dream", "apps/small/src/part.dream", "packages/order/src/order.dream", "apps/small/src/main.dream"][r.below(4)];
            let item = NEW_IMPL.replace('#', &r.below(3).to_string());
            sources.iter_mut().filter(|s| s.0 == place).for_each(|s| s.1 = format!("use level\n{item}\n{}", s.1));
        }
        1 => {
            let folder = ["apps/small/", "apps/whole/", "packages/accounts/", "packages/level/"][r.below(4)];
            sources.retain(|s| !s.0.starts_with(folder));
        }
        2 => {
            let name = format!("apps/extra_{}/main.dream", r.below(3));
            sources.retain(|s| s.0 != name);
            sources.push((name, "use level\n\nstruct Mine {}\nimpl level.Level for Mine {\n    fn level(self) -> u32 { 5 }\n}\n\nfn main() needs Out { Out.println(\"{level.of(Mine {})}\") }\n".into()));
        }
        3 => {
            let root = ["[workspace]\n", "[workspace]\nmembers = [\"packages\", \"apps\"]\n", "[workspace]\nmembers = [\"packages\", \"apps/small\"]\n"][r.below(3)];
            sources.iter_mut().filter(|s| s.0 == ROOT).for_each(|s| s.1 = root.into());
        }
        k => {
            let (mut modules, others): (Sources, Sources) = std::mem::take(sources).into_iter().partition(|s| s.0.ends_with(".dream"));
            match k {
                _ if modules.is_empty() => {}
                4..7 => in_a_file(edit_body)(r, &mut modules),
                _ => edit_items(r, &mut modules),
            }
            modules.extend(others);
            *sources = modules;
        }
    }
}

#[derive(PartialEq)]
struct OfAll {
    code: Option<i32>,
    said: String,
    programs: Vec<(String, Vec<u8>)>,
}
impl OfAll {
    fn describe(&self) -> String {
        format!("exit code {:?}, programs {:?}\n{}", self.code, self.programs.iter().map(|p| (&p.0, p.1.len())).collect::<Vec<_>>(), self.said)
    }
}

fn work_on_all(dir: &Path, how: &str, is_kept: bool) -> (OfAll, bool) {
    let mut c = command(&COMPILER, dir, &[how, ".", if is_kept { "--cache=.dream" } else { "--no-cache" }, "--time"]);
    let o = c.env("DREAM_DIAGNOSTICS", "brief").output().unwrap();
    let text = String::from_utf8(o.stderr).unwrap();
    let is_of_a_table = |l: &&str| l.split_whitespace().nth(1).is_some_and(|n| n.parse::<f64>().is_ok()) && l.contains('.') && !l.contains(".dream") || l.starts_with("phase  ");
    let is_quick = text.contains("\ncompare ");
    let out = String::from_utf8(o.stdout).unwrap();
    let mut said = String::new();
    let into = format!(".dream{}build: ", std::path::MAIN_SEPARATOR);
    for l in text.lines().filter(|l| !is_of_a_table(l)).chain(out.lines()) {
        let counts: Vec<u32> = l.split(", ").filter_map(|p| p.split(' ').next()?.parse().ok()).collect();
        said += &match &counts[..] {
            [passed, failed, rest @ ..] if l.contains(" passed, ") => format!("{} hold, {failed} failed\n", passed + rest.iter().sum::<u32>()),
            _ => format!("{}\n", l.split(&into).next().unwrap()),
        };
    }
    let built = dir.join(".dream/build");
    let mut programs = vec![];
    if how == "build" && o.status.success() {
        programs.extend(std::fs::read_dir(&built).into_iter().flatten().flatten().map(|e| (e.file_name().to_string_lossy().into_owned(), std::fs::read(e.path()).unwrap())));
        programs.sort();
    }
    (OfAll { code: o.status.code(), said, programs }, is_quick)
}

#[test]
fn work_on_a_workspace_after_edits_equals_clean_work() {
    let number = |name: &str, usual: usize| std::env::var(name).ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(usual);
    let (first, cases, steps) = (number("DREAM_FUZZ_FROM", 0), number("DREAM_FUZZ", 16), 16);
    let root = fresh(&format!("edits-workspace-{first}"));
    let (accepted, quick, chances) = (AtomicUsize::new(0), AtomicUsize::new(0), AtomicUsize::new(0));
    let failed = std::sync::Mutex::new(vec![]);
    let run = |case: usize| {
        let mut r = Rng::new((first + case) as u64);
        let [kept, clean] = ["kept", "clean"].map(|d| root.join((first + case).to_string()).join(d));
        let mut good = a_workspace();
        let mut last = good.clone();
        let mut seen = HashSet::new();
        for step in 0..steps {
            let mut now = if r.chance(30) { last } else { good.clone() };
            if step > 0 {
                (0..r.range(1, 2)).for_each(|_| edit_workspace(&mut r, &mut now));
            }
            let _ = std::fs::remove_dir_all(&clean);
            for dir in [&kept, &clean] {
                std::fs::create_dir_all(dir).unwrap();
                save(dir, &now);
                let above = ["apps", "packages"].map(|f| dir.join(f));
                for app in above.iter().flat_map(std::fs::read_dir).flatten().flatten().map(|e| e.path()).chain(above.iter().filter(|f| f.is_dir()).cloned()) {
                    if !now.iter().any(|s| dir.join(&s.0).starts_with(&app)) {
                        remove(&app);
                    }
                }
            }
            let how = ["check", "build", "test", "editor"][r.below(4)];
            let [shown_clean, shown_kept] = [&clean, &kept].map(|d| dream_base::system::shown(d).to_string_lossy().into_owned());
            let [quoted_clean, quoted_kept] = [&clean, &kept].map(|d| d.to_string_lossy().replace('\\', "\\\\"));
            let place = |b: &Built| b.diagnostics.replace(&shown_clean, &shown_kept).replace(&quoted_clean, &quoted_kept);
            if how == "editor" && now[0].0.ends_with(".dream") {
                let asked = ((first + case) * steps + step) as u64;
                let one = seen_in_the_editor(|| command(&COMPILER, &kept, &[]), &kept, &now, true, asked);
                if std::fs::read_to_string(kept.join(".dream/apart")).is_ok_and(|t| !t.trim().is_empty()) {
                    last = now;
                    continue;
                }
                let other = seen_in_the_editor(|| command(&COMPILER, &clean, &[]), &clean, &now, false, asked);
                assert!((one.code, place(&one)) == (other.code, place(&other)), "step {step} in the editor in {}\nincremental: {}\nclean: {}", kept.display(), one.describe(), place(&other));
                last = now;
                continue;
            }
            let (whole, _) = work_on_all(&clean, how, false);
            let is_new = seen.insert(how);
            for again in 0..1 + r.below(2) {
                let (mut reused, is_quick) = work_on_all(&kept, how, true);
                if reused.said != whole.said && reused.said.lines().any(|l| now.iter().any(|s| s.0.starts_with(&format!("{l}/")) || s.0.starts_with(&format!("packages/{l}/")))) {
                    reused.said = whole.said.clone();
                }
                reused.programs.retain(|p| whole.programs.iter().any(|w| w.0 == p.0));
                wait_for_new_states(&kept);
                assert!(reused == whole, "step {step}, {how}, {again} in {}\nincremental: {}\nclean: {}", kept.display(), reused.describe(), whole.describe());
                if again == 0 && !is_new {
                    chances.fetch_add(1, Ordering::Relaxed);
                    quick.fetch_add(is_quick as usize, Ordering::Relaxed);
                }
            }
            if whole.code == Some(0) {
                accepted.fetch_add(1, Ordering::Relaxed);
                good = now.clone();
            }
            last = now;
        }
        remove(&root.join((first + case).to_string()));
    };
    par_for(cases, 1, |case| {
        if failed.lock().unwrap().len() < FAILURES
            && let Err(why) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(case)))
        {
            let why = why.downcast::<String>().map_or_else(|why| why.downcast_ref::<&str>().unwrap_or(&"").to_string(), |why| *why);
            failed.lock().unwrap().push((first + case, why));
        }
    });
    let failed = failed.into_inner().unwrap();
    assert!(failed.is_empty(), "cases {failed:?} failed");
    let quick = quick.into_inner() as f64 / chances.into_inner() as f64;
    println!("{} accepted, {quick:.2} took over the last state where there was one", accepted.into_inner());
    assert!(quick > 0.15, "{quick}");
}

const WITH_SHADERS: &str = include_str!("data/with_shaders.dream");

#[test]
fn programs_with_shaders_are_rebuilt_as_clean_ones() {
    let steps: [(&str, &str, bool); 11] = [
        ("STEP: u32 = 3", "STEP: u32 = 5", false),
        ("x *% STEP", "x *% STEP +% 1", true),
        ("x * 0.5", "x * 0.25", true),
        ("x == 7", "x == 8", true),
        ("fn third(", "// one line more\n\nfn third(", true),
        ("fn altered(at: At, mut values: [u32], by: u32) { values[at.index] = changed(values[at.index]) +% by }", "fn altered(at: At, mut values: [u32], by: u32) { values[at.index] = changed(values[at.index]) -% by }", true),
        ("[shade(seen.shade), 0.0, 0.0, 1.0]", "[shade(seen.shade), 0.5, 0.0, 1.0]", true),
        ("let x = if corner.vertex == 1 { wide } else { -1.0 }", "let far = wide\n    let x = if corner.vertex == 1 { far } else { -1.0 }", true),
        ("@shader.kernel(64)\nfn divided", "@shader.kernel(32)\nfn divided", false),
        ("struct Seen { shade: f32 }", "struct Seen { shade: f32, other: f32 = 1.0 }", false),
        ("var sum = of", "var sum = 1 + of", true),
    ];
    let root = fresh("edits-shaders");
    dream_base::par::par_map(MODES.len(), 1, |k| {
        let (how, dir) = (MODES[k], root.join(k.to_string()));
        std::fs::create_dir_all(&dir).unwrap();
        let mut text = WITH_SHADERS.to_owned();
        let mut all = vec![(text.clone(), false)];
        for (from, to, is_quick) in steps {
            assert_eq!(text.matches(from).count(), 1, "{from}");
            text = text.replace(from, to);
            all.push((text.clone(), is_quick));
        }
        all.push((WITH_SHADERS.to_owned(), false));
        for (text, is_quick) in all {
            save(&dir, &vec![("main.dream".into(), text.clone())]);
            let mut compiler = command(&COMPILER, &dir, &[]);
            compiler.env("DREAM_SHOW_EVERY_CRASH", "1").env("DREAM_COMPARES_ANSWERS", "1");
            let (clean, reused) = (build(&dir, how, "--no-cache", "clean"), build_with(compiler, &dir, how, "--cache=store", "program"));
            assert!(clean.code == Some(0), "{}", clean.describe());
            assert!(reused == clean, "{how:?} of {text}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
            assert!(reused.quick || !is_quick, "{how:?} of {text}\nwas built anew");
            wait_for_new_states(&dir);
        }
    });
    remove(&root);
}

const NAMES_A_VARIABLE_LIKE_A_FUNCTION: &str = "struct Seen { shade: i64 }\n\ncomptime fn picked_from(name: str) -> Code { quote { $(Code.ident(name)) } }\n\npub fn picked(x: i64) -> i64 { x * 2 + 1 }\n\nmacro twice(args: Tokens, item: Item) -> Item\n{\n    item.beside(quote {\n        pub struct $(Code.ident(\"Twice{item.name}\")) {}\n        impl $(Code.ident(\"Twice{item.name}\")) {\n            pub fn both(seen: Seen) -> i64 {\n                let picked = picked($(Code.ident(item.name))(seen))\n                picked + $(Code.ident(item.name))(seen)\n            }\n        }\n    })\n}\n\n@twice\nfn shown(seen: Seen) -> i64 { seen.shade + 1 }\n\n@twice\nfn hidden(seen: Seen) -> i64 { seen.shade - 1 }\n\nfn main()\n    needs Out\n{\n    let seen = Seen { shade: 20 }\n    Out.println(\"{Twiceshown.both(seen)} {Twicehidden.both(seen)}\")\n}\n";

#[test]
fn a_macro_may_name_a_variable_like_a_function_of_its_module() {
    let steps = [
        ("seen.shade + 1 ", "seen.shade + 2 ", true),
        ("seen.shade - 1 ", "seen.shade - 3 ", true),
        ("hidden(seen: Seen)", "hidden(seen: Seen, more: i64 = 1)", false),
        ("seen.shade - 3 ", "seen.shade - 3 * more ", true),
        ("x * 2 + 1", "x * 3 + 1", true),
    ];
    let dir = fresh("edits-names-of-macros");
    let mut text = NAMES_A_VARIABLE_LIKE_A_FUNCTION.to_owned();
    for (from, to, is_quick) in [("", "", false)].into_iter().chain(steps) {
        assert!(from.is_empty() || text.matches(from).count() == 1, "{from}");
        text = if from.is_empty() { text } else { text.replace(from, to) };
        save(&dir, &vec![("main.dream".into(), text.clone())]);
        let mut compiler = command(&COMPILER, &dir, &[]);
        compiler.env("DREAM_SHOW_EVERY_CRASH", "1").env("DREAM_COMPARES_ANSWERS", "1");
        let (clean, reused) = (build(&dir, MODES[0], "--no-cache", "clean"), build_with(compiler, &dir, MODES[0], "--cache=store", "program"));
        assert!(clean.code == Some(0), "{}", clean.describe());
        assert!(reused == clean, "{text}\nincremental: {}\nclean: {}", reused.describe(), clean.describe());
        assert!(reused.quick || !is_quick, "{text}\nwas built anew after `{to}`");
        wait_for_new_states(&dir);
    }
    remove(&dir);
}

#[test]
fn builds_after_edits_of_closures_and_iterators_equal_clean_builds() {
    let asks_for_a_layout = |t: &str| ["-> Iter<", "move |", "comptime "].iter().any(|w| t.contains(w));
    let corpus: Vec<Sources> = corpus_files().iter().map(|p| alone(p)).filter(|s| asks_for_a_layout(&s[0].1)).collect();
    assert!(corpus.len() > 60);
    campaign("edits-closures", 80, 6, &MODES, in_a_file(edit), |i| corpus[i % corpus.len()].clone());
}

#[test]
fn builds_after_edits_of_programs_with_shaders_equal_clean_builds() {
    let programs = |i: usize| match i % 3 {
        0 => vec![("main.dream".into(), WITH_SHADERS.to_owned())],
        1 => alone(&repository().join("tests/run/shader_troubles.dream")),
        _ => alone(&repository().join("tests/run/groups_of_a_kernel.dream")),
    };
    campaign("edits-shaders-corpus", 18, 8, &SHADER_MODES, in_a_file(edit), programs);
    campaign("edits-shaders-items", 12, 8, &ITEM_MODES, edit_items, programs);
}

#[derive(Clone, Copy, PartialEq)]
struct Named {
    kind: usize,
    number: u32,
    is_elsewhere: bool,
}

#[derive(Clone)]
struct Together {
    macros: [Option<usize>; 4],
    named: [Option<Named>; 4],
    calls: [[bool; 4]; 2],
    direct: [bool; 4],
    has_side: bool,
    plain: [u32; 3],
    misses: Option<usize>,
    tests: [bool; 3],
    fault: Option<(usize, usize)>,
}

const NAMED: [&str; 3] = ["pub fn far_#() -> u32 { % }\n", "pub const FAR_#: u32 = %\n", "pub struct Far_# { n: u32 }\nimpl Far_# {\n    pub fn worth(self) -> u32 { self.n +% % }\n}\n"];
const NAME: [&str; 3] = ["far_#", "FAR_#", "Far_#"];
const WORTH: [&str; 3] = ["far_#()", "FAR_#", "(Far_# { n: 1 }).worth()"];
const WRITES: [&str; 10] = [
    "pub macro m_#(args: Tokens, item: Item) -> Item { item.with_body(quote { % }) }\n",
    "pub macro m_#(args: Tokens, item: Item) -> Item {\n    let name = Code.ident(\"near_{item.name}\")\n    item.beside(quote { fn $name() -> u32 { % } })\n}\n",
    "pub macro m_#(input: Tokens) -> Code { quote { % } }\n",
    "pub macro m_#(input: Tokens) -> Code { quote { fn $input() -> u32 { % } } }\n",
    "pub macro m_#(args: Tokens, item: Item) -> Item {\n    item.with_body(quote {\n        Out.println(\"{%} so\")\n        2\n    })\n}\n",
    "pub macro m_#(args: Tokens, item: Item) -> Item {\n    let body = item.body.unwrap()\n    item.with_body(quote {\n        let all = [%, 1]\n        all[0] +% $body\n    })\n}\n",
    "pub macro m_#(input: Tokens) -> Code {\n    quote {\n        fn $input() -> u32 {\n            provide Alloc = Arena {}\n            let all: Vec<u32> = [%, 3]\n            all.len as u32\n        }\n    }\n}\n",
    "pub macro m_#(args: Tokens, item: Item) -> Item {\n    let body = item.body.unwrap()\n    item.with_body(quote {\n        provide Alloc = Arena {}\n        let all: Vec<u32> = [%, $body]\n        all.len as u32\n    })\n}\n",
    "pub macro m_#(args: Tokens, item: Item) -> Item { item.with_body(quote { % }) }\n",
    "pub macro m_#(args: Tokens, item: Item) -> Item {\n    let body = item.body.unwrap()\n    item.with_body(quote {\n        let all = [%, 1]\n        all[0] +% $body\n    })\n}\n",
];
const CALLS: [&str; 10] = [
    "@m_#\nfn called_#() -> u32 { 3 }\n",
    "@m_#\nfn called_#() -> u32 { 3 }\n",
    "fn called_#() -> u32 { m_#! {} }\n",
    "m_#! { called_# }\n",
    "@m_#\nfn called_#() -> u32\n    needs Out\n{\n    3\n}\n",
    "@m_#\nfn called_#() -> u32 { 5 }\n",
    "m_#! { called_# }\n",
    "@m_#\nfn called_#() -> u32 { 6 }\n",
    "fn called_#() -> u32 {\n    @m_#\n    fn inner_#() -> u32 { 7 }\n    inner_#()\n}\n",
    "struct Door_# { a: u32 }\nimpl Door_# {\n    fn text(self) -> u32 {\n        @m_#\n        fn inner_#() -> u32 { 8 }\n        inner_#()\n    }\n}\nfn called_#() -> u32 { (Door_# { a: 1 }).text() }\n",
];

const FAULTS: [&str; 5] = ["\nfn wrong() -> u32 { \"text\" }\n", "\nfn open( {\n", "\n}\n", "\nfn nobody() -> u32 { is_not_there() }\n", "\nfn less(n: u32) -> u32 { n - 1 }\n"];

impl Together {
    fn new(r: &mut Rng) -> Together {
        let named = |r: &mut Rng| Some(Named { kind: r.below(3), number: r.below(90) as u32, is_elsewhere: r.chance(50) });
        let mut t = Together { macros: [None; 4], named: [None; 4], calls: [[false; 4]; 2], direct: [false; 4], has_side: r.chance(60), plain: [1, 2, 3], misses: None, tests: [0; 3].map(|_| r.chance(40)), fault: None };
        for k in 0..4 {
            t.macros[k] = Some(r.below(WRITES.len()));
            t.named[k] = named(r);
            t.calls = t.calls.map(|mut c| {
                c[k] = r.chance(60);
                c
            });
        }
        t
    }
    fn is_in_main(k: usize) -> bool {
        k % 2 == 1
    }
    fn edit(&mut self, r: &mut Rng) {
        self.misses = self.misses.filter(|_| r.chance(30));
        self.fault = if r.chance(25) { Some((r.below(FAULTS.len() + 1), r.below(4))) } else { None };
        for _ in 0..r.range(1, 4) {
            let k = r.below(4);
            match r.below(12) {
                0..=2 => {
                    let gone = [0; 5].map(|_| r.chance(75));
                    self.macros[k] = self.macros[k].filter(|_| !gone[0]);
                    self.named[k] = self.named[k].filter(|_| !gone[1]);
                    self.calls[0][k] &= !gone[2];
                    self.calls[1][k] &= !gone[3];
                    self.direct[k] &= !gone[4];
                }
                3 | 4 => {
                    let new = Together::new(r);
                    (self.macros[k], self.named[k]) = (self.macros[k].or(new.macros[k]), self.named[k].or(new.named[k]));
                    self.calls[r.below(2)][k] = true;
                    self.direct[k] |= r.chance(30);
                }
                5 => self.named[k] = Together::new(r).named[k],
                6 => self.macros[k] = Together::new(r).macros[k],
                7 => self.has_side = !self.has_side,
                8 | 9 => self.tests[r.below(3)] ^= true,
                10 => self.misses = Some(r.below(12)),
                _ => self.plain[r.below(3)] += 1,
            }
        }
        if r.chance(85) {
            let gives_up = r.chance(60);
            for k in 0..4 {
                let is_called = self.calls.iter().any(|c| c[k]);
                if self.macros[k].is_none() && is_called {
                    if gives_up { self.calls.iter_mut().for_each(|c| c[k] = false) } else { self.macros[k] = Some(r.below(WRITES.len())) }
                }
                if self.named[k].is_none() && (self.macros[k].is_some() || self.direct[k]) {
                    if gives_up && !self.calls.iter().any(|c| c[k]) {
                        (self.macros[k], self.direct[k]) = (None, false);
                    } else {
                        self.named[k] = Together::new(r).named[k];
                    }
                }
            }
        }
    }
    fn text(&self) -> Sources {
        let worth = |k: usize| WORTH[self.named[k].map_or(0, |n| n.kind)].replace('#', &k.to_string());
        let home = |k: usize| if self.named[k].is_some_and(|n| n.is_elsewhere) { "parts" } else if Together::is_in_main(k) { "main" } else { "making" };
        let mut files = [("main", String::new()), ("making", String::new()), ("parts", String::new()), ("side", String::new())];
        let uses_macros = "use std.macros.{Code, Item, Tokens}\n";
        for (file, text) in &mut files {
            let in_side = *file == "side";
            let own = |k: &usize| self.macros[*k].is_some() && (if Together::is_in_main(*k) { "main" } else { "making" }) == *file;
            let calls = &self.calls[in_side as usize];
            let is_program = matches!(*file, "main" | "side");
            let called: Vec<usize> = (0..4).filter(|k| is_program && calls[*k]).collect();
            let direct: Vec<usize> = (0..4).filter(|k| *file == "main" && self.direct[*k]).collect();
            if (0..4).any(|k| own(&k)) {
                *text += uses_macros;
            }
            if (0..4).any(|k| own(&k) && self.macros[k].is_some_and(|m| m == 6 || m == 7)) {
                *text += "use std.alloc.Arena\n";
            }
            for k in 0..4 {
                let macro_home = if Together::is_in_main(k) { "main" } else { "making" };
                if called.contains(&k) && macro_home != *file {
                    *text += &format!("use {macro_home}.m_{k}\n");
                }
                let wants = own(&k) || direct.contains(&k);
                if wants && home(k) != *file && self.named[k].is_some() {
                    *text += &format!("use {}.{}\n", home(k), NAME[self.named[k].map_or(0, |n| n.kind)].replace('#', &k.to_string()));
                }
            }
            if *file == "main" && self.has_side {
                *text += "use side\n";
            }
            for k in 0..4 {
                if home(k) == *file
                    && let Some(n) = self.named[k]
                {
                    *text += &format!("\n{}", NAMED[n.kind].replace('#', &k.to_string()).replace("+% %", "+@ %").replace('%', &n.number.to_string()).replace("+@", "+%"));
                }
                if own(&k) {
                    *text += &format!("\n{}", WRITES[self.macros[k].unwrap()].replace('#', &k.to_string()).replace("+%", "+@").replace('%', &worth(k)).replace("+@", "+%"));
                }
                if called.contains(&k) {
                    *text += &format!("\n{}", CALLS[self.macros[k].unwrap_or(0)].replace('#', &k.to_string()));
                }
            }
            if !is_program {
                continue;
            }
            let mut sum: Vec<String> = called.iter().map(|k| if self.macros[*k] == Some(1) { format!("near_called_{k}() +% called_{k}()") } else { format!("called_{k}()") }).collect();
            sum.extend(direct.iter().map(|k| worth(*k)));
            sum.push(format!("plain_{file}(1)"));
            *text += &format!("\nfn plain_{file}(n: u32) -> u32 {{ n +% {} }}\n", self.plain[in_side as usize]);
            if *file == "main" {
                let of_test = |i: usize| ["test \"plain\"(n: u32) {\n    assert plain_main(n) == n +% 1 || n > 0\n}\n", "test \"rest\"(n: u8, most: usize) {\n    assert rest(n as u32) != 7 || most > n as usize || n > 0\n}\n", "test \"one\" {\n    assert plain_main(1) > 1\n}\n"][i];
                (0..3).filter(|i| self.tests[*i]).for_each(|i| *text += &format!("\n{}", of_test(i)));
                sum.extend(self.has_side.then(|| "side.all()".to_owned()));
                *text += &format!("\nfn rest(n: u32) -> u32 {{ n *% {} }}\n\nfn main()\n    needs Out\n{{\n    Out.println(\"{{rest({})}}\")\n}}\n", self.plain[2], sum.join(" +% "));
            } else {
                *text += &format!("\npub fn all() -> u32\n    needs Out\n{{\n    {}\n}}\n", sum.join(" +% "));
            }
        }
        let mut imports = 0;
        for (_, text) in &mut files {
            let stays = |line: &&str| {
                imports += line.starts_with("use ") as usize;
                !line.starts_with("use ") || self.misses != Some(imports - 1)
            };
            *text = text.split_inclusive('\n').filter(stays).collect();
        }
        if let Some((kind, file)) = self.fault {
            let text = &mut files[file].1;
            match FAULTS.get(kind) {
                Some(fault) => *text += fault,
                None => _ = text.rfind('}').map(|at| text.remove(at)),
            }
        }
        files.into_iter().filter(|f| f.0 == "main" || !f.1.is_empty() && (f.0 != "side" || self.has_side)).map(|(name, text)| (format!("{name}.dream"), text)).collect()
    }
}

const PLAIN_MODES: [&[&str]; 5] = [&["check"], &["build"], &["build", "-O"], &["test", "--no-run"], EDITOR];

fn jumps<M: Clone>(name: &str, cases: usize, steps: usize, start: impl Fn(&mut Rng, usize) -> M + Sync, edit: impl Fn(&mut Rng, &mut M) + Sync, text: impl Fn(&M) -> Sources + Sync) {
    let number = |name: &str| std::env::var(name).ok().and_then(|v| v.parse::<usize>().ok());
    if std::env::var("DREAM_FUZZ_ONLY").is_ok_and(|only| only != name) {
        return;
    }
    let (first, cases) = (number("DREAM_FUZZ_FROM").unwrap_or(0), number("DREAM_FUZZ").unwrap_or(cases));
    let root = fresh(&format!("{name}-{first}"));
    let (right, wrong, quick) = (AtomicUsize::new(0), AtomicUsize::new(0), AtomicUsize::new(0));
    let failed = std::sync::Mutex::new(vec![]);
    let run = |seed: usize| {
        let mut r = Rng::new(seed as u64);
        let folders = ["one", "two"].map(|f| root.join(seed.to_string()).join(f));
        folders.iter().for_each(|f| std::fs::create_dir_all(f).unwrap());
        ["std.new", "std32.new"].iter().for_each(|new| std::fs::create_dir_all(root.join(seed.to_string()).join("of_all/dream").join(new)).unwrap());
        let mut all = vec![start(&mut r, seed)];
        let mut now = all[0].clone();
        for step in 0..steps {
            if step > 0 {
                if r.chance(40) {
                    now = all[r.below(all.len())].clone();
                }
                if r.chance(70) {
                    edit(&mut r, &mut now);
                }
            }
            all.push(now.clone());
            let sources = text(&now);
            let dir = folders[r.below(2)].clone();
            save(&dir, &sources);
            let chosen = r.below(PLAIN_MODES.len());
            let takes_all = r.chance(25);
            for (i, how) in PLAIN_MODES.iter().enumerate().filter(|(i, _)| takes_all || *i == chosen) {
                let compiler = || {
                    let mut compiler = command(&COMPILER, &dir, &[]);
                    compiler.env("XDG_CACHE_HOME", root.join(seed.to_string()).join("of_all")).env("DREAM_SHARES", "always").env("DREAM_SHOW_EVERY_CRASH", "1").env("DREAM_COMPARES_ANSWERS", "1");
                    if seed % 2 == 1 {
                        compiler.env("DREAM_REFRESH", "always");
                    }
                    compiler
                };
                let asked = (seed * steps + step) as u64;
                let (clean, reused) = std::thread::scope(|s| {
                    let reused = s.spawn(|| if *how == EDITOR { seen_in_the_editor(&compiler, &dir, &sources, true, asked) } else { build_with(compiler(), &dir, how, OF_USER, "program") });
                    (if *how == EDITOR { seen_in_the_editor(&compiler, &dir, &sources, false, asked) } else { build(&dir, how, "--no-cache", "clean") }, reused.join().unwrap())
                });
                assert!(reused == clean, "{name}: case {seed}, step {step}, mode {i} {how:?} in {}\nincremental: {}\nclean: {}", dir.display(), reused.describe(), clean.describe());
                if clean.code == Some(0) { &right } else { &wrong }.fetch_add(1, Ordering::Relaxed);
                quick.fetch_add(reused.quick as usize, Ordering::Relaxed);
                if seed % 4 != 2 {
                    wait_for_new_states(&dir);
                }
            }
        }
        folders.iter().for_each(|f| wait_for_new_states(f));
        remove(&root.join(seed.to_string()));
    };
    par_for(cases, 1, |case| {
        if failed.lock().unwrap().len() < FAILURES
            && let Err(why) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(first + case)))
        {
            let why = why.downcast::<String>().map_or_else(|why| why.downcast_ref::<&str>().unwrap_or(&"").to_string(), |why| *why);
            failed.lock().unwrap().push((first + case, why));
        }
    });
    let failed = failed.into_inner().unwrap();
    println!("{name}: {cases} cases from {first}: {right:?} right, {wrong:?} refused, {quick:?} with a state, {} different", failed.len());
    assert!(failed.is_empty(), "{}", failed.into_iter().map(|f| f.1).collect::<Vec<_>>().join("\n\n"));
    remove(&root);
}

#[test]
fn builds_after_jumps_between_texts_in_two_folders_equal_clean_builds() {
    jumps("jumps-together", 60, 10, |r, _| Together::new(r), |r, t| t.edit(r), Together::text);
    let corpus: Vec<Sources> = corpus_files().iter().map(|p| alone(p)).filter(|s| s[0].1.contains("macro ")).collect();
    jumps("jumps-items", 20, 10, |r, i| if i % 3 == 0 { several_modules() } else { corpus[r.below(corpus.len())].clone() }, edit_items, Sources::clone);
}
