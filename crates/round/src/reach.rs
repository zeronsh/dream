use crate::parts::Program;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

const FOLDERS: [&str; 7] = ["std", "packages", "examples", "apps", "bench", "tests", "editors"];
const WITHOUT_TESTS: [&str; 4] = ["README.md", "LICENSE", "land.sh", ".gitignore"];
const PACKAGE: char = '@';
const FAR: usize = 100;
const NEVER: usize = usize::MAX;

pub struct Reach {
    pub root: PathBuf,
    pub changed: Vec<String>,
    crates: BTreeMap<String, BTreeSet<String>>,
    modules: BTreeMap<String, BTreeSet<String>>,
}

fn git(root: &Path, args: &[&str]) -> Result<Vec<String>, String> {
    let said = Command::new("git").args(args).current_dir(root).output().map_err(|e| format!("git does not start: {e}"))?;
    if !said.status.success() {
        return Err(String::from_utf8_lossy(&said.stderr).trim().to_owned());
    }
    Ok(String::from_utf8_lossy(&said.stdout).lines().map(str::to_owned).collect())
}

fn text(path: &Path) -> String {
    String::from_utf8_lossy(&std::fs::read(path).unwrap_or_default()).into_owned()
}

pub fn all_below(path: &Path, found: &mut Vec<PathBuf>) {
    for path in std::fs::read_dir(path).into_iter().flatten().flatten().map(|e| e.path()) {
        if path.is_dir() { all_below(&path, found) } else { found.push(path) }
    }
}

pub fn modules_in(text: &str) -> BTreeSet<String> {
    let named = |rest: &str| rest.split(|c: char| !c.is_ascii_alphanumeric() && c != '_').next().unwrap_or("").to_owned();
    let mut found: BTreeSet<String> = text.split("std.").skip(1).map(named).filter(|n| !n.is_empty()).collect();
    found.extend(text.split("use ").skip(1).map(named).filter(|n| !n.is_empty()).map(|n| format!("{PACKAGE}{n}")));
    for list in text.split("std.{").skip(1) {
        found.extend(list.split('}').next().unwrap_or("").split(',').map(|n| named(n.trim())).filter(|n| !n.is_empty()));
    }
    found
}

pub fn closed(graph: &BTreeMap<String, BTreeSet<String>>, from: &BTreeSet<String>) -> BTreeMap<String, usize> {
    let mut found: BTreeMap<String, usize> = from.iter().map(|n| (n.clone(), 0)).collect();
    let mut last: Vec<String> = from.iter().cloned().collect();
    for depth in 1.. {
        last = last.iter().filter_map(|n| graph.get(n)).flatten().filter(|n| !found.contains_key(*n)).cloned().collect::<BTreeSet<_>>().into_iter().collect();
        if last.is_empty() {
            break;
        }
        found.extend(last.iter().map(|n| (n.clone(), depth)));
    }
    found
}

fn sources_of(program: &Program) -> Vec<PathBuf> {
    if program.name.ends_with(".lib") || program.name.ends_with(".main") {
        let mut all = vec![];
        all_below(&program.folder.join("src"), &mut all);
        return all;
    }
    let mut all = vec![program.source.clone()];
    let mut next = 0;
    while next < all.len() {
        let (file, said) = (all[next].clone(), text(&all[next]));
        let folder = file.parent().unwrap_or(Path::new("")).to_owned();
        let mut path: Option<String> = None;
        for line in said.lines().map(str::trim) {
            if let Some(p) = line.strip_prefix("#[path = \"").and_then(|l| l.split('"').next()) {
                path = Some(p.into());
            } else if let Some(name) = line.trim_start_matches("pub ").strip_prefix("mod ").and_then(|l| l.strip_suffix(';')) {
                let places = path.take().map_or(vec![folder.join(format!("{name}.rs")), folder.join(name).join("mod.rs"), file.with_extension("").join(format!("{name}.rs"))], |p| vec![folder.join(p)]);
                all.extend(places.into_iter().find(|p| p.is_file()).filter(|p| !all.contains(p)));
            }
        }
        next += 1;
    }
    all
}

impl Reach {
    pub fn since(root: &Path, commit: &str) -> Result<Reach, String> {
        let base = git(root, &["merge-base", commit, "HEAD"])?.concat();
        let mut changed = git(root, &["diff", "--name-only", &base])?;
        changed.extend(git(root, &["ls-files", "--others", "--exclude-standard"])?);
        Reach::of(root, changed)
    }

    pub fn of(root: &Path, changed: Vec<String>) -> Result<Reach, String> {
        let manifest = text(&root.join("Cargo.toml"));
        let places: BTreeMap<&str, &str> = manifest.lines().filter_map(|l| Some((l.split_once(" = ")?.0, l.split_once("path = \"crates/")?.1.split('"').next()?))).collect();
        let mut crates = BTreeMap::new();
        for folder in std::fs::read_dir(root.join("crates")).map_err(|e| e.to_string())?.flatten().map(|e| e.path()) {
            let own = text(&folder.join("Cargo.toml"));
            let uses = places.iter().filter(|(name, _)| own.lines().any(|l| l.strip_prefix(**name).is_some_and(|r| r.starts_with(['.', ' ', '='])))).map(|(_, place)| place.to_string()).collect();
            crates.insert(folder.file_name().unwrap_or_default().to_string_lossy().into_owned(), uses);
        }
        let mut modules = BTreeMap::new();
        for file in std::fs::read_dir(root.join("std")).map_err(|e| e.to_string())?.flatten().map(|e| e.path()).filter(|p| p.extension().is_some_and(|e| e == "dream")) {
            modules.insert(file.file_stem().unwrap_or_default().to_string_lossy().into_owned(), modules_in(&text(&file)));
        }
        for package in std::fs::read_dir(root.join("packages")).map_err(|e| e.to_string())?.flatten().map(|e| e.path()).filter(|p| p.is_dir()) {
            let mut files = vec![];
            all_below(&package, &mut files);
            let said: String = files.iter().filter(|f| f.extension().is_some_and(|e| e == "dream")).map(|f| text(f)).collect();
            modules.insert(format!("{PACKAGE}{}", package.file_name().unwrap_or_default().to_string_lossy()), modules_in(&said));
        }
        Ok(Reach { root: root.to_owned(), changed, crates, modules })
    }

    pub fn told(&self) -> String {
        format!("{} changed files: {}", self.changed.len(), self.changed.iter().take(12).cloned().collect::<Vec<_>>().join(" "))
    }

    pub fn is_nothing(&self) -> bool {
        self.changed.iter().all(|f| WITHOUT_TESTS.contains(&&**f))
    }

    pub fn to_build(&self) -> Vec<String> {
        let own: Vec<(&str, &str)> = self.changed.iter().filter_map(|f| f.strip_prefix("crates/")?.split_once('/')).collect();
        if own.len() < self.changed.len() || own.iter().any(|(k, _)| !self.crates.contains_key(*k)) {
            return vec![];
        }
        let reached = |k: &String| own.iter().any(|(c, file)| if file.starts_with("tests/") { k == c } else { closed(&self.crates, &[k.clone()].into()).contains_key(*c) });
        let mut args = vec![];
        for folder in self.crates.keys().filter(|k| reached(k)) {
            args.extend(["-p".to_owned(), self.package(folder)]);
        }
        args
    }

    pub fn package(&self, folder: &str) -> String {
        let manifest = text(&self.root.join("crates").join(folder).join("Cargo.toml"));
        manifest.lines().find_map(|l| Some(l.strip_prefix("name = \"")?.trim_end_matches('"').to_owned())).unwrap_or(folder.to_owned())
    }

    pub fn distance(&self, program: &Program) -> usize {
        let sources = sources_of(program);
        let said: String = sources.iter().map(|s| text(s)).collect();
        let named: BTreeSet<&str> = said.split('"').filter(|p| p.len() > 2 && p.len() < 100 && !p.contains([' ', '\n', '{'])).map(|p| p.trim_start_matches("../").trim_end_matches('/')).filter(|p| FOLDERS.contains(&p.split('/').next().unwrap_or(""))).collect();
        let crates = closed(&self.crates, &[program.krate.clone()].into());
        let mut used: Option<BTreeMap<String, usize>> = None;
        self.changed.iter().filter(|f| !WITHOUT_TESTS.contains(&&***f)).map(|file| {
            if sources.iter().any(|s| s.strip_prefix(&self.root).is_ok_and(|s| s == Path::new(file)) || s.canonicalize().is_ok_and(|s| s == self.root.join(file))) {
                return 0;
            }
            if let Some((krate, rest)) = file.strip_prefix("crates/").and_then(|f| f.split_once('/')) {
                let is_a_test = rest.starts_with("tests/") && rest.ends_with(".rs");
                return if is_a_test { NEVER } else { crates.get(krate).map_or(NEVER, |d| d + 1) };
            }
            let folder = file.split('/').next().unwrap_or("");
            if !FOLDERS.contains(&folder) {
                return FAR;
            }
            if named.iter().any(|n| Path::new(file).starts_with(n) || *file == format!("{n}.dream")) {
                return 1;
            }
            let module = file.strip_prefix("std/").and_then(|f| f.strip_suffix(".dream")).map(str::to_owned);
            let Some(module) = module.or_else(|| Some(format!("{PACKAGE}{}", file.strip_prefix("packages/")?.split('/').next()?))) else { return NEVER };
            let used = used.get_or_insert_with(|| {
                let mut files = vec![];
                for place in named.iter().map(|n| self.root.join(n)) {
                    if place.is_dir() { all_below(&place, &mut files) } else { files.extend([place.with_extension("dream"), place]) }
                }
                files.retain(|f| f.extension().is_some_and(|e| e == "dream"));
                let mut own = modules_in(&said);
                files.iter().for_each(|f| own.extend(modules_in(&text(f))));
                own.insert("prelude".into());
                closed(&self.modules, &own)
            });
            used.get(&module).map_or(NEVER, |d| d + 2)
        }).min().unwrap_or(NEVER)
    }

    pub fn reaches(&self, program: &Program) -> bool {
        self.distance(program) != NEVER
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn modules_are_found_however_they_are_named() {
        let found: Vec<String> = modules_in("use std.sort\nuse std.{map, vec.Vec}\nuse html.html\nlet a = std.str.of(1)\n").into_iter().collect();
        assert_eq!(found, ["@html", "@std", "map", "sort", "str", "vec"]);
    }

    #[test]
    fn what_is_used_by_what_is_used_is_farther() {
        let graph = [("a", "b"), ("b", "c"), ("c", "a")].map(|(a, b)| (a.to_owned(), [b.to_owned()].into())).into();
        let found = closed(&graph, &["a".to_owned()].into());
        assert_eq!(found, [("a".to_owned(), 0), ("b".to_owned(), 1), ("c".to_owned(), 2)].into());
    }
}
