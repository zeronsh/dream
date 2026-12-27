use crate::cli::Options;
use crate::format::write_whole;
use crate::frontend::Checked;
use crate::modules::embedded;
use crate::packages::{self, Access};
use crate::rights::{self, Rights};
use dream_base::packages::Member;
use dream_package::git::Address;
use dream_package::workspace::{root_above, root_around};
use dream_package::manifest::{plain_folder, with_dependency, without_dependency};
use dream_package::{Content, DESCRIPTION, Dependency, Lock, Manifest, Source, name};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

struct Home {
    folder: PathBuf,
    within: Option<String>,
}
impl Home {
    fn of_here() -> Result<Home, String> {
        Ok(match root_around(Path::new(""))? {
            Some((folder, _, within)) => Home { folder, within: Some(within) },
            None => Home { folder: PathBuf::new(), within: None },
        })
    }
    fn file(&self) -> PathBuf {
        self.folder.join(DESCRIPTION)
    }
    fn shown(&self) -> String {
        self.file().display().to_string()
    }
    fn path_from_it(&self, what: &str) -> String {
        let Some(within) = self.within.as_ref().filter(|_| !Path::new(what).is_absolute()) else { return what.to_owned() };
        let mut parts: Vec<&str> = vec![];
        for part in within.split('/').chain(what.split('/')).filter(|p| !p.is_empty() && *p != ".") {
            match parts.last() {
                Some(last) if part == ".." && *last != ".." => _ = parts.pop(),
                _ => parts.push(part),
            }
        }
        if parts.is_empty() { ".".into() } else { parts.join("/") }
    }
}
const PROGRAM: &str = "fn greeting(name: str) -> String\n    needs Alloc\n{\n    \"Hello, {name}!\"\n}\n\nfn main()\n    needs Out, Alloc\n{\n    Out.println(greeting(\"world\"))\n}\n\ntest \"a greeting has the name\" {\n    assert greeting(\"you\") == \"Hello, you!\"\n}\n";

fn write_new(file: &Path, text: &str) -> Result<(), String> {
    if let Some(folder) = file.parent() {
        std::fs::create_dir_all(folder).map_err(|e| format!("cannot create {}: {e}", folder.display()))?;
    }
    write_whole(file, text)
}

pub fn new(o: &Options) -> Result<ExitCode, String> {
    let folder = &o.inputs[0];
    if std::fs::read_dir(folder).is_ok_and(|mut f| f.next().is_some()) || folder.is_file() {
        return Err(format!("{} exists already and is not empty", folder.display()));
    }
    let name = folder.file_name().and_then(|n| n.to_str()).unwrap_or_default();
    if o.of_packages {
        name::check(name)?;
    }
    std::fs::create_dir_all(folder).map_err(|e| format!("cannot create {}: {e}", folder.display()))?;
    let above = root_above(folder)?.map(|(root, m, within)| (m.workspace.is_some_and(|w| w.holds(&within)), dream_base::system::shown(&root.join(DESCRIPTION)).to_owned(), within));
    if above.as_ref().is_none_or(|a| !a.0) {
        write_new(&folder.join(".gitignore"), "/.dream/\n")?;
    }
    let place = match &above {
        Some((true, root, _)) if o.of_packages => format!("all packages and programs of {} use it with `use {name}`", root.display()),
        Some((true, root, _)) => format!("it belongs to {}", root.display()),
        Some((false, root, within)) => format!("add \"{within}\" to `members` in {} to make it part of that workspace", root.display()),
        None => format!("a program next to it uses it after `dream add ../{name}`"),
    };
    if !o.of_packages {
        write_new(&folder.join("src/main.dream"), PROGRAM)?;
        let typed = folder.display().to_string();
        let typed = if typed.contains(' ') { format!("\"{typed}\"") } else { typed };
        println!("{} is a program: `cd {typed}` and `dream run`, `dream test`{}", folder.display(), if above.is_some() { format!("; {place}") } else { String::new() });
        return Ok(ExitCode::SUCCESS);
    }
    let module = format!("pub fn double(n: i64) -> i64\n    requires n < 1 << 62 && n > -(1 << 62)\n    ensures result == 2 * n\n{{\n    n + n\n}}\n\ntest \"double\" {{\n    assert double(21) == 42\n}}\n");
    write_new(&folder.join(DESCRIPTION), &format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\n"))?;
    write_new(&folder.join("src").join(format!("{name}.dream")), &module)?;
    println!("{} is a package: `dream test {}`; {place}", folder.display(), folder.display());
    Ok(ExitCode::SUCCESS)
}

fn description(folder: &Path) -> Result<(String, Manifest), String> {
    let file = folder.join(DESCRIPTION);
    let text = match std::fs::read_to_string(&file) {
        Ok(t) => t,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => String::new(),
        Err(e) => return Err(format!("cannot read {}: {e}", file.display())),
    };
    let manifest = Manifest::parse(&text).map_err(|m| m.within(&file))?;
    Ok((text, manifest))
}

pub fn list_official(folder: &Path, names: &[&str]) -> Result<Vec<String>, String> {
    let (text, manifest) = description(folder)?;
    let (mut new, mut told) = (text.clone(), vec![]);
    for name in names.iter().filter(|n| !manifest.dependencies.iter().any(|d| d.name == **n)) {
        let source = Source::Official(packages::fetcher(Access::Look).official(name)?.version());
        new = with_dependency(&new, &Dependency { name: name.to_string(), source, line: 0 }).map_err(|m| m.to_string())?;
        told.push(format!("{}: `{name}` is listed", folder.join(DESCRIPTION).display()));
    }
    if new != text {
        write_whole(&folder.join(DESCRIPTION), &new)?;
    }
    Ok(told)
}

fn put(home: &Home, before: &str, after: &str) -> Result<Vec<(String, String)>, String> {
    let write = |text: &str| if text.is_empty() { std::fs::remove_file(home.file()).map_err(|e| format!("cannot delete {}: {e}", home.shown())) } else { write_whole(&home.file(), text) };
    let old = Lock::read(&home.folder)?;
    write(after)?;
    let resolved = Manifest::parse(after).map_err(|m| m.to_string()).and_then(|m| packages::resolve(&home.folder, &m, Access::Build));
    match resolved {
        Ok((_, new)) => {
            let version = |l: &Lock, name: &str| l.packages.iter().filter(|p| p.name == name).map(|p| p.version.to_string()).collect::<Vec<_>>().join(" and ");
            let mut names: Vec<&String> = old.packages.iter().chain(&new.packages).map(|p| &p.name).collect();
            names.sort();
            names.dedup();
            let changed = |name: &&String| {
                let of = |l: &Lock| l.packages.iter().filter(|p| &p.name == *name).map(|p| (p.version, p.source.clone())).collect::<Vec<_>>();
                of(&old) != of(&new)
            };
            Ok(names.into_iter().filter(changed).map(|n| (n.clone(), format!("{} -> {}", some(version(&old, n)), some(version(&new, n))))).collect())
        }
        Err(e) => {
            write(before)?;
            Err(e)
        }
    }
}
fn some(version: String) -> String {
    if version.is_empty() { "none".into() } else { version }
}

pub fn alone(change: impl FnOnce() -> Result<ExitCode, String>) -> Result<ExitCode, String> {
    crate::own_program::alone_in(&Home::of_here()?.folder, change)
}

pub fn add(o: &Options) -> Result<ExitCode, String> {
    let what = &o.words[0];
    let fetcher = packages::fetcher(o.access());
    let home = Home::of_here()?;
    let is_plain = name::check(what).is_ok();
    if (o.commit.is_some() || o.folder.is_some()) && (is_plain || Path::new(what).is_dir()) {
        return Err(format!("`--commit` and `--folder` are for the address of a git repository, and `{what}` is none"));
    }
    let folder = plain_folder(o.folder.as_deref().unwrap_or("")).ok_or("`--folder` is a folder inside of the repository")?;
    let (name, source) = if is_plain && !Path::new(what).join(DESCRIPTION).is_file() {
        (what.clone(), Source::Official(fetcher.official(what).map_err(|e| if embedded(&format!("std.{what}")).is_some() { format!("`{what}` is a module of std and needs no package: write `use std.{what}`; `dream api std.{what}` shows it") } else { e })?.version()))
    } else if Path::new(what).is_dir() {
        let name = name_of(&Content::Folder(PathBuf::from(what)), what)?;
        if let Some((folder, manifest, within)) = root_above(Path::new(what))?.filter(|r| home.within.is_some() && dream_base::system::whole(&packages::root_of(&r.0)).ok() == dream_base::system::whole(&packages::root_of(&home.folder)).ok()) {
            if manifest.workspace.is_some_and(|w| w.holds(&within)) {
                println!("`{name}` belongs to the workspace in {}: `use {name}` is enough", folder.join(DESCRIPTION).display());
                return Ok(ExitCode::SUCCESS);
            }
            return Err(format!("`{name}` lies in the folder of the workspace and does not belong to it: add \"{within}\" to `members` in {}, then `use {name}` is enough", folder.join(DESCRIPTION).display()));
        }
        (name, Source::Path(home.path_from_it(what.trim_end_matches('/'))))
    } else {
        let address = Address::parse(what)?;
        let commit = match &o.commit {
            Some(name) => fetcher.named(&address, name)?,
            None => {
                let named = Path::new(&folder).file_name().and_then(|n| n.to_str()).unwrap_or(address.last_name()).to_owned();
                fetcher.newest(&named, &address, None)?.commit
            }
        };
        let shown = Path::new(&folder).file_name().and_then(|n| n.to_str()).unwrap_or(address.last_name()).to_owned();
        let source = Source::Git { address, commit, folder };
        (name_of(&fetcher.content(&shown, &source, &home.folder, None, (1, 1))?, what)?, source)
    };
    let (text, manifest) = description(&home.folder)?;
    let new = with_dependency(&text, &Dependency { name: name.clone(), source: source.clone(), line: 0 }).map_err(|m| m.to_string())?;
    let changed = put(&home, &text, &new)?;
    println!("{} lists `{name}`, from {source}{}", home.shown(), if manifest.dependencies.iter().any(|d| d.name == name) { ", in place of what was there" } else { "" });
    tell(o, &home, &changed)
}

fn name_of(content: &Content, place: &str) -> Result<String, String> {
    let manifest = content.manifest()?.ok_or_else(|| format!("there is no {DESCRIPTION} in {place}, so it is no package; one in a folder of a repository is named with `--folder=DIR`"))?;
    manifest.name.ok_or_else(|| format!("{DESCRIPTION} in {place} has no `[package]` with a `name`, so it is a program and no package"))
}

pub fn remove(o: &Options) -> Result<ExitCode, String> {
    let home = Home::of_here()?;
    let (text, _) = description(&home.folder)?;
    let mut new = text.clone();
    for name in &o.words {
        new = without_dependency(&new, name).map_err(|m| m.to_string())?.ok_or_else(|| format!("{} does not list `{name}`", home.shown()))?;
    }
    put(&home, &text, &new)?;
    println!("{} no longer lists {}", home.shown(), o.words.join(", "));
    Ok(ExitCode::SUCCESS)
}

pub fn update(o: &Options) -> Result<ExitCode, String> {
    let home = Home::of_here()?;
    let (text, manifest) = description(&home.folder)?;
    if let Some(odd) = o.words.iter().find(|w| !manifest.dependencies.iter().any(|d| d.name == **w)) {
        let near = name::near(odd, manifest.dependencies.iter().map(|d| &d.name[..])).map_or(String::new(), |n| format!("; did you mean `{n}`?"));
        return Err(format!("{} does not list `{odd}`{near}", home.shown()));
    }
    let fetcher = packages::fetcher(o.access());
    let lock = Lock::read(&home.folder)?;
    let mut new = text.clone();
    for d in manifest.dependencies.iter().filter(|d| o.words.is_empty() || o.words.contains(&d.name)) {
        let source = match &d.source {
            Source::Path(_) | Source::Official(_) if o.commit.is_some() => return Err(format!("`--commit` is for a package from a git repository, and `{}` is from {}", d.name, d.source)),
            Source::Path(_) => continue,
            Source::Official(v) => {
                let has = fetcher.official(&d.name)?.version();
                if has.line() != v.line() && o.words.is_empty() {
                    println!("`{}` stays at {v}: this compiler has {has}, whose changes can break programs; `dream update {}` takes it", d.name, d.name);
                    continue;
                }
                Source::Official(has)
            }
            Source::Git { address, folder, commit } => {
                let line = lock.held(&d.name, &d.source).map(|l| l.version.line());
                let commit = match &o.commit {
                    Some(name) => fetcher.named(address, name)?,
                    None => fetcher.newest(&d.name, address, line)?.within(commit),
                };
                Source::Git { address: address.clone(), commit, folder: folder.clone() }
            }
        };
        new = with_dependency(&new, &Dependency { source, ..d.clone() }).map_err(|m| m.to_string())?;
    }
    let changed = put(&home, &text, &new)?;
    if changed.is_empty() {
        println!("nothing is newer");
        return Ok(ExitCode::SUCCESS);
    }
    tell(o, &home, &changed)
}

fn tell(o: &Options, home: &Home, changed: &[(String, String)]) -> Result<ExitCode, String> {
    changed.iter().for_each(|(name, versions)| println!("  {name}: {versions}"));
    let of_all = Options { inputs: home.within.iter().map(|_| packages::root_of(&home.folder).to_owned()).collect(), ..o.clone() };
    let whole = Whole::of(if home.within.is_some() { &of_all } else { o })?;
    let names: Vec<String> = changed.iter().map(|c| c.0.clone()).collect();
    let is_open = whole.show(&names, o.accept)?;
    if is_open {
        println!("the program does not build before that is accepted: `dream trust --accept{}`", if let [one] = &names[..] { format!(" {one}") } else { String::new() });
    }
    Ok(ExitCode::SUCCESS)
}

pub struct Whole {
    pub checked: Checked,
    rights: Vec<Rights>,
}

impl Whole {
    pub fn of(o: &Options) -> Result<Whole, String> {
        let checked = Checked::with_whole_packages(o)?;
        let rights = checked.rights();
        Ok(Whole { checked, rights })
    }
    pub fn uses_packages(&self) -> bool {
        self.members().iter().any(|m| !m.is_ours)
    }
    pub fn members(&self) -> &[Member] {
        &self.checked.sources().packages.members
    }
    pub fn rights_of(&self, member: usize) -> &Rights {
        &self.rights[member]
    }
    pub fn show(&self, names: &[String], accept: bool) -> Result<bool, String> {
        if accept && self.checked.errors > 0 {
            return Err("nothing is accepted while the program has errors, since what its packages ask for is not known yet: `dream check` shows the errors".into());
        }
        let mut is_open = false;
        let mut accepted: BTreeMap<(String, String), Vec<String>> = BTreeMap::new();
        for (m, rights) in self.members().iter().zip(&self.rights).filter(|(m, _)| !m.is_ours && (names.is_empty() || names.contains(&m.name))) {
            println!("{} from {}", m.title(), m.from);
            if m.is_experimental {
                println!("  it is experimental: what it offers can change with every version");
            }
            if m.is_vouched_for {
                println!("  it is part of the compiler and trusted like std: nothing has to be accepted");
            }
            let is_told = |line: &str| !m.is_vouched_for || line.starts_with("needs ") || line.starts_with("takes ");
            for (line, at) in rights.iter().filter(|r| is_told(r.0)) {
                let state = match m.accepted.contains(line) {
                    _ if m.is_vouched_for => "uses",
                    true => "accepted",
                    false if accept => "accepted now",
                    false if line.starts_with(rights::OF_TESTS) => "for tests",
                    false => "NEW",
                };
                is_open |= state == "NEW";
                let sources = self.checked.sources();
                let place = sources.loc(sources.called(*at).lo).map_or(String::new(), |l| format!(", {}:{}", l.file.path.display(), l.line));
                println!("  {state:<12}  {line}   ({}{place})", rights::meaning(line));
            }
            match rights.keys().filter(|line| !is_told(line)).count() {
                0 => {}
                n => println!("  and {n} assumptions of its trusted modules, which the tests of the compiler hold"),
            }
            let is_known = self.checked.errors == 0;
            for line in m.accepted.iter().filter(|a| !rights.contains_key(*a)) {
                println!("  {:<12}  {line}", if is_known { "no longer" } else { "accepted" });
            }
            if !is_known {
                println!("  what else it asks for is not known before the errors are gone");
            } else if rights.is_empty() && !m.is_vouched_for {
                println!("  it asks for nothing: no trusted module, no C, no service of the system");
            }
            if !m.is_vouched_for {
                accepted.insert((m.name.clone(), m.version.clone()), rights.keys().cloned().collect());
            }
        }
        if accept {
            let folder = &self.checked.folder;
            let mut lock = Lock::read(folder)?;
            for p in &mut lock.packages {
                if let Some(lines) = accepted.remove(&(p.name.clone(), p.version.to_string())) {
                    p.accepted = lines.into_iter().collect();
                }
            }
            packages::write_lock(folder, &lock)?;
        }
        Ok(is_open)
    }
}
