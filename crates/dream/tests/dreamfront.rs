use dream_ast::TokenKind;
use dream_base::par::par_map;
use dream_base::{FileId, SourceMap};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

fn front(mode: &str) -> &'static Path {
    static BUILT: [OnceLock<PathBuf>; 2] = [const { OnceLock::new() }; 2];
    BUILT[(mode == "--release") as usize].get_or_init(|| {
        let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("dreamfront{mode}"));
        let o = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", mode, "examples/dreamfront/main.dream", "-o"]).arg(&out).current_dir(repository()).output().unwrap();
        assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
        out
    })
}

fn dream_files() -> Vec<String> {
    let root = repository();
    let mut found = vec![];
    let mut pending: Vec<PathBuf> = ["std", "examples", "tests", "bench", "crates"].iter().map(|d| root.join(d)).collect();
    while let Some(dir) = pending.pop() {
        for entry in std::fs::read_dir(&dir).into_iter().flatten().flatten() {
            let path = entry.path();
            if path.is_dir() && path.join("dream.toml").is_file() {
                continue;
            } else if path.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|e| e == "dream") {
                found.push(path.strip_prefix(&root).unwrap().to_str().unwrap().replace('\\', "/"));
            }
        }
    }
    found.sort();
    found
}

const AT_ONCE: usize = 48;

fn asked(command: &str, files: &[&String]) -> (bool, String, String) {
    let o = Command::new(front("--debug")).arg(command).args(files).current_dir(repository()).output().unwrap();
    (o.status.success(), String::from_utf8(o.stdout).unwrap(), String::from_utf8_lossy(&o.stderr).into_owned())
}

fn told_together(command: &str, all: &[(&String, String)]) -> String {
    let head = |file: &str| if ["tokens", "tree", "fmt"].contains(&command) { format!("== {file}\n") } else { String::new() };
    all.iter().map(|(file, wanted)| head(file) + wanted).collect()
}

fn answers(command: &str, files: &[String], wanted: impl Fn(FileId, &SourceMap) -> Option<String> + Sync) {
    let alone = |file: &String, wanted: &str| {
        let (ended_well, got, errors) = asked(command, &[file]);
        if ended_well && got == wanted {
            return None;
        }
        let line = got.lines().zip(wanted.lines()).position(|(a, b)| a != b).unwrap_or(got.lines().count().min(wanted.lines().count()));
        let show = |s: &str| s.lines().nth(line).unwrap_or("nothing").to_owned();
        Some(format!("{file}, line {}: `{}` instead of `{}` {errors}", line + 1, show(&got), show(wanted)))
    };
    let groups: Vec<&[String]> = files.chunks(AT_ONCE).collect();
    let wrong = par_map(groups.len(), 1, |i| {
        let of = |file: &'_ String| {
            let mut sources = SourceMap::default();
            let id = sources.add(file, "module", std::fs::read_to_string(repository().join(file)).unwrap());
            wanted(id, &sources)
        };
        let all: Vec<(&String, String)> = groups[i].iter().filter_map(|file| Some((file, of(file)?))).collect();
        if let [_, _, ..] = all[..] {
            let (ended_well, got, errors) = asked(command, &all.iter().map(|a| a.0).collect::<Vec<_>>());
            if ended_well && errors.is_empty() && got == told_together(command, &all) {
                return all.first().and_then(|(file, wanted)| alone(file, wanted)).into_iter().collect();
            }
        }
        let mut wrong: Vec<String> = all.iter().filter_map(|(file, wanted)| alone(file, wanted)).collect();
        if wrong.is_empty() && all.len() > 1 {
            wrong.push(format!("{} and the {} files after it are right one by one and wrong together", all[0].0, all.len() - 1));
        }
        wrong
    });
    let wrong: Vec<String> = wrong.into_iter().flatten().collect();
    assert!(wrong.is_empty(), "`dreamfront {command}` is wrong for {} of {} files\n{}", wrong.len(), files.len(), wrong[..wrong.len().min(12)].join("\n"));
}

fn is_accepted(id: FileId, sources: &SourceMap) -> bool {
    dream_parse::parse_file(id, sources.file(id)).1.is_empty()
}

fn verdict(id: FileId, sources: &SourceMap) -> Option<String> {
    Some(if is_accepted(id, sources) { "accepted\n" } else { "rejected\n" }.to_owned())
}

fn tokens(id: FileId, sources: &SourceMap) -> Option<String> {
    let file = sources.file(id);
    is_accepted(id, sources).then(|| dream_parse::dump::tokens(&dream_parse::parse_file(id, file).0, file.base))
}

fn tree(id: FileId, sources: &SourceMap) -> Option<String> {
    let file = sources.file(id);
    is_accepted(id, sources).then(|| dream_parse::dump::tree(&dream_parse::parse_as_written(id, file).0, file.base))
}

fn formatted(id: FileId, sources: &SourceMap) -> Option<String> {
    formatted_within(id, sources, dream_fmt::LIMIT)
}

fn formatted_within(id: FileId, sources: &SourceMap, limit: usize) -> Option<String> {
    is_accepted(id, sources).then(|| dream_fmt::format_with(id, sources.file(id), limit, &[]).unwrap_or_else(|_| panic!("{} is refused within {limit} columns", sources.file(id).path.display())).text)
}

#[test]
fn every_file_of_the_repository_reads_alike() {
    let files = dream_files();
    assert!(files.len() > 200);
    answers("verdict", &files, verdict);
    answers("tokens", &files, tokens);
    answers("tree", &files, tree);
    answers("fmt", &files, formatted);
    answers("fmt-45", &files, |id, sources| formatted_within(id, sources, 45));
}

#[test]
fn bodies_of_macros_that_are_ordinary_code_are_laid_out_alike() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("bodies");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let mut names = vec![];
    for file in dream_files() {
        let mut text = std::fs::read_to_string(repository().join(&file)).unwrap();
        let mut sources = SourceMap::default();
        let id = sources.add(&file, "", &text[..]);
        let mut called = dream_fmt::called(&dream_parse::parse_file(id, sources.file(id)).0);
        called.retain(|c| c.len() == 1);
        if called.is_empty() {
            continue;
        }
        text.extend(called.iter().map(|c| format!("\n@format\nmacro {}(input: Tokens) -> Code {{ input }}\n", c[0])));
        let path = dir.join(file.replace('/', "_"));
        std::fs::write(&path, text).unwrap();
        names.push(path.to_str().unwrap().to_owned());
    }
    assert!(names.len() > 60, "{}", names.len());
    answers("fmt", &names, formatted);
    answers("fmt-45", &names, |id, sources| formatted_within(id, sources, 45));
}

struct Random(u64);
impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as usize % n
    }
}

fn damaged(text: &str, r: &mut Random) -> String {
    const PIECES: [&str; 27] = ["(", ")", "[", "]", "{", "}", ",", ";", ":", ".", "..", "=>", "|", "<", ">", "=", "-", "?", "+|=", "decreases", "true", "if", "fn", "match", "\"", "x", "\n"];
    let mut text = text.to_owned();
    for _ in 0..1 + r.below(3) {
        let mut sources = SourceMap::default();
        let id = sources.add("a", "a", &text[..]);
        let toks: Vec<(usize, usize)> = dream_parse::parse_file(id, sources.file(id)).0.tokens.iter().filter(|t| t.kind != TokenKind::Eof).map(|t| ((t.lo - 1) as usize, (t.hi - 1) as usize)).collect();
        if toks.len() < 2 {
            return text;
        }
        let i = r.below(toks.len() - 1);
        let ((lo, hi), next) = (toks[i], toks[i + 1]);
        match r.below(6) {
            0 | 1 => text.replace_range(lo..hi, ""),
            2 => text.insert_str(lo, &format!("{} ", PIECES[r.below(PIECES.len())])),
            3 => text.replace_range(lo..hi, PIECES[r.below(PIECES.len())]),
            4 if next.0 >= hi => {
                let swapped = format!("{}{}{}", &text[next.0..next.1], &text[hi..next.0], &text[lo..hi]);
                text.replace_range(lo..next.1, &swapped);
            }
            4 => {}
            _ if r.below(4) == 0 => text.truncate(hi),
            _ => text.replace_range(hi..next.0.max(hi), " "),
        }
    }
    text
}

#[test]
fn damaged_files_get_the_same_verdict_and_trees() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("damaged");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let rounds: usize = std::env::var("DREAM_ROUNDS").ok().and_then(|r| r.parse().ok()).unwrap_or(2);
    let files = dream_files();
    let made = par_map(files.len(), 1, |i| {
        let mut r = Random(files[i].bytes().fold(0x9e37_79b9_7f4a_7c15, |h: u64, b| (h ^ b as u64).wrapping_mul(0x100_0000_01b3)) | 1);
        let text = std::fs::read_to_string(repository().join(&files[i])).unwrap();
        (0..rounds).map(|k| (format!("{}.{k}.dream", files[i].replace('/', "_")), damaged(&text, &mut r))).collect::<Vec<_>>()
    });
    let mut names = vec![];
    for (name, text) in made.into_iter().flatten() {
        let path = dir.join(name);
        std::fs::write(&path, text).unwrap();
        names.push(path.to_str().unwrap().to_owned());
    }
    answers("verdict", &names, verdict);
    answers("tree", &names, tree);
    answers("fmt", &names, formatted);
}

fn programs(dirs: &[&str]) -> Vec<String> {
    let is_program = |f: &String| dirs.iter().any(|d| f.starts_with(d)) && std::fs::read_to_string(repository().join(f)).unwrap().lines().any(|l| l.starts_with("fn main(") || l.starts_with("pub fn main("));
    let packages: Vec<String> = std::fs::read_dir(repository().join("packages")).unwrap().map(|e| e.unwrap().file_name().into_string().unwrap()).collect();
    let files = dream_files();
    let takes_a_package = |f: &String| {
        let text = std::fs::read_to_string(repository().join(f)).unwrap();
        text.lines().filter_map(|l| l.strip_prefix("use ")).any(|m| packages.iter().any(|p| m.strip_prefix(&p[..]).is_some_and(|rest| rest.is_empty() || rest.starts_with(['.', ' ']))))
    };
    let folder = |f: &String| folder_of(f).to_owned();
    let with_packages: std::collections::HashSet<String> = files.iter().filter(|f| f.starts_with("examples/") && takes_a_package(f)).map(folder).collect();
    files.iter().filter(|f| is_program(f) && !with_packages.contains(&folder(f))).cloned().collect()
}

fn folder_of(file: &str) -> &str {
    file.rsplit_once('/').unwrap().0
}

fn module_of(file: &str) -> &str {
    file.rsplit_once('/').unwrap().1.strip_suffix(".dream").unwrap()
}

fn names(root: &Path, file: &str) -> Vec<String> {
    let o = Command::new(front("--release")).arg("names").arg(repository().join("std")).arg(file).current_dir(root).output().unwrap();
    assert!(o.status.success(), "{file}: {}", String::from_utf8_lossy(&o.stderr));
    String::from_utf8(o.stdout).unwrap().lines().map(str::to_owned).collect()
}

fn without_place(line: &str) -> String {
    line.split_once(": error[").unwrap_or_else(|| panic!("{line}")).1.replacen("]: ", " ", 1)
}

fn unresolved(root: &Path, file: &str) -> Vec<String> {
    names(root, file).iter().map(|l| without_place(l)).collect()
}

fn unresolved_together(root: &Path, name: &str, files: &[&String]) -> Vec<Vec<String>> {
    let is_read = |file: &String| {
        let mut sources = SourceMap::default();
        let id = sources.add(file, "module", std::fs::read_to_string(root.join(file)).unwrap());
        is_accepted(id, &sources) && is_a_name(file)
    };
    let (together, alone): (Vec<&String>, Vec<&String>) = files.iter().partition(|f| is_read(f));
    let said = if together.is_empty() { vec![] } else { names(root, &all_of(root, name, &together)) };
    let of = |file: &String| said.iter().filter(|l| l.strip_prefix(&file[..]).is_some_and(|rest| rest.starts_with(':'))).map(|l| without_place(l)).collect::<Vec<_>>();
    let told: Vec<Vec<String>> = files.iter().map(|f| if alone.contains(f) { unresolved(root, f) } else { of(f) }).collect();
    let of_the_group: usize = files.iter().zip(&told).filter(|(f, _)| !alone.contains(f)).map(|(_, t)| t.len()).sum();
    assert_eq!(of_the_group, said.len(), "{name}: {}", said.join("\n"));
    told
}

fn is_a_name(file: &String) -> bool {
    let mut sources = SourceMap::default();
    let id = sources.add("a", "a", format!("use {}\n", module_of(file)));
    is_accepted(id, &sources)
}

fn all_of(root: &Path, name: &str, files: &[&String]) -> String {
    let all = format!("tests/run/{name}.dream");
    std::fs::write(root.join(&all), files.iter().map(|f| format!("use {}\n", module_of(f))).collect::<String>()).unwrap();
    all
}

#[test]
fn every_name_of_a_valid_program_resolves() {
    let files = programs(&["tests/run/", "tests/foreign/", "examples/"]);
    assert!(files.len() > 100);
    let (together, alone): (Vec<&String>, Vec<&String>) = files.iter().partition(|f| folder_of(f) == "tests/run" && is_a_name(f));
    assert!(together.len() > 100);
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("valid");
    let _ = std::fs::remove_dir_all(&dir);
    copy_sources(&repository().join("tests/run"), &dir.join("tests/run"));
    let groups: Vec<(PathBuf, String)> = (together.chunks(AT_ONCE).enumerate())
        .map(|(i, group)| (dir.clone(), all_of(&dir, &format!("all_of_group_{i}"), group)))
        .chain(alone.into_iter().map(|f| (repository(), f.clone())))
        .collect();
    let wrong = par_map(groups.len(), 1, |i| {
        let found = names(&groups[i].0, &groups[i].1);
        (!found.is_empty()).then(|| found.join("\n"))
    });
    let wrong: Vec<String> = wrong.into_iter().flatten().collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

fn renamed(text: &str, r: &mut Random) -> String {
    let mut sources = SourceMap::default();
    let id = sources.add("a", "a", text);
    let names: Vec<(usize, usize)> = dream_parse::parse_file(id, sources.file(id)).0.tokens.iter().filter(|t| t.kind == TokenKind::Ident).map(|t| ((t.lo - 1) as usize, (t.hi - 1) as usize)).collect();
    let (lo, hi) = names[r.below(names.len())];
    let (from, to) = names[r.below(names.len())];
    let new = if r.below(3) == 0 { text[from..to].to_owned() } else { format!("{}q", &text[lo..hi]) };
    format!("{}{new}{}", &text[..lo], &text[hi..])
}

fn copy_sources(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap().flatten() {
        let (path, target) = (entry.path(), to.join(entry.file_name()));
        if path.is_file() {
            std::fs::copy(&path, &target).unwrap();
        } else if path.is_dir() && entry.file_name() != ".dream" {
            copy_sources(&path, &target);
        }
    }
}

#[test]
fn a_check_with_parentheses_is_reported_like_the_compiler_does() {
    let file = "tests/fail/a_check_with_parentheses.dream";
    let o = Command::new(env!("CARGO_BIN_EXE_dream")).args(["check", "--diagnostics=text", file]).current_dir(repository()).output().unwrap();
    let text = String::from_utf8_lossy(&o.stderr).into_owned();
    let said: Vec<String> = text.lines().filter_map(|l| l.strip_prefix("error[")).map(|l| l.replacen("]: ", " ", 1)).collect();
    assert_eq!(unresolved(&repository(), file), said);
}

#[test]
fn renamed_names_are_reported_like_the_compiler_does() {
    const NAMING: [&str; 7] = ["E0100", "E0101", "E0103", "E0104", "E0110", "E0111", "E0204"];
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("renamed");
    let _ = std::fs::remove_dir_all(&dir);
    copy_sources(&repository().join("tests/run"), &dir.join("tests/run"));
    let rounds: usize = std::env::var("DREAM_ROUNDS").ok().and_then(|r| r.parse().ok()).unwrap_or(1);
    let files = programs(&["tests/run/"]);
    let all: Vec<String> = (0..files.len() * rounds).map(|i| files[i % files.len()].replacen("tests/run/", "", 1)).enumerate().map(|(i, f)| match f.rsplit_once('/') {
        Some((parent, name)) => format!("tests/run/{parent}/renamed_{i}_{name}"),
        None => format!("tests/run/renamed_{i}_{f}"),
    }).collect();
    par_map(all.len(), 1, |i| {
        let mut r = Random(0x9e37_79b9_7f4a_7c15 ^ (i as u64 + 1) << 20);
        std::fs::write(dir.join(&all[i]), renamed(&std::fs::read_to_string(repository().join(&files[i % files.len()])).unwrap(), &mut r)).unwrap();
    });
    let (together, alone): (Vec<&String>, Vec<&String>) = all.iter().partition(|f| folder_of(f) == "tests/run");
    let groups: Vec<&[&String]> = together.chunks(AT_ONCE).chain(alone.chunks(1)).collect();
    let found = par_map(groups.len(), 1, |i| match groups[i] {
        [one] => vec![unresolved(&dir, one)],
        group => unresolved_together(&dir, &format!("all_of_group_{i}"), group),
    });
    let found: std::collections::HashMap<&String, Vec<String>> = groups.concat().into_iter().zip(found.into_iter().flatten()).collect();
    let results = par_map(all.len(), 1, |i| {
        let changed = &all[i];
        let o = Command::new(env!("CARGO_BIN_EXE_dream")).args(["check", "--diagnostics=text", changed]).current_dir(&dir).output().unwrap();
        let text = String::from_utf8_lossy(&o.stderr).into_owned() + &String::from_utf8_lossy(&o.stdout);
        let said: Vec<String> = text.lines().filter_map(|l| l.strip_prefix("error[")).map(|l| l.replacen("]: ", " ", 1)).collect();
        let mut wanted: Vec<String> = said.iter().filter(|l| NAMING.iter().any(|c| l.starts_with(c))).cloned().collect();
        let mut got = found[changed].clone();
        got.sort();
        got.dedup();
        wanted.sort();
        wanted.dedup();
        let is_syntax = |l: &String| l.starts_with("E00");
        let fits = match () {
            _ if wanted.is_empty() => got.is_empty() || !o.status.success(),
            _ if !got.is_empty() && got.iter().all(is_syntax) => said.iter().any(is_syntax),
            _ => got.iter().all(|g| said.contains(g)),
        };
        let wrong = (!fits).then(|| format!("{changed}: {} instead of {}", got.join(", "), wanted.join(", ")));
        (wrong, !wanted.is_empty(), !wanted.is_empty() && got == wanted)
    });
    let wrong: Vec<&str> = results.iter().filter_map(|r| r.0.as_deref()).collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    let (named, same) = (results.iter().filter(|r| r.1).count(), results.iter().filter(|r| r.2).count());
    assert!(named > files.len() * rounds / 3 && same * 10 >= named * 9, "{same} of {named} programs with unknown names get the same errors");
}
