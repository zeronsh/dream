use crate::children::{end_with_its_own, is_asked_to_stop, starts_alone};
use crate::times::{Times, UNKNOWN};
use dream_base::json::Json;
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Read};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::mpsc::{Receiver, channel};
use std::thread::JoinHandle;
use std::time::Duration;

const MOST_WORK_OF_A_PART: f64 = 60.0;
const OTHER_PROFILES: &str = "CARGO_PROFILE_";
pub const STOPPED: &str = "the round was stopped";
const LOOKS_EVERY: Duration = Duration::from_millis(20);
const ALONE: [&str; 1] = ["dream.budget"];

#[derive(Clone, Debug)]
pub struct Program {
    pub name: String,
    pub krate: String,
    pub folder: PathBuf,
    pub source: PathBuf,
    pub file: PathBuf,
    pub runs_binaries: bool,
}

#[derive(Clone, Debug)]
pub struct Part {
    pub name: String,
    pub program: Program,
    pub tests: Vec<String>,
    pub about: Vec<String>,
    pub is_whole: bool,
    pub is_ignored: bool,
    pub is_alone: bool,
    pub is_owed: bool,
    pub work: f64,
}

impl Part {
    pub fn left_out(&self) -> String {
        match self.tests.len() {
            0 | 1 => format!("{} (no time)", self.name),
            n => format!("{} and {} more tests (no time)", self.name, n - 1),
        }
    }
}

pub struct Building {
    child: Child,
    found: Receiver<Program>,
    said: JoinHandle<String>,
}

impl Building {
    pub fn begin(root: &Path, which: &[String], profile: Option<&str>) -> Result<Building, String> {
        let mut args: Vec<&str> = vec!["test", "--quiet", "--locked", "--no-run", "--message-format=json-render-diagnostics"];
        if !which.iter().any(|a| a == "--lib" || a == "--test") {
            args.push("--tests");
        }
        args.extend(profile.iter().flat_map(|p| ["--profile", *p]));
        if which.is_empty() { args.push("--workspace") } else { args.extend(which.iter().map(String::as_str)) }
        let cargo = std::env::var_os("CARGO").unwrap_or("cargo".into());
        let mut cargo = Command::new(cargo);
        for (name, _) in std::env::vars_os().filter(|(name, _)| name.to_str().is_some_and(|n| n.starts_with(OTHER_PROFILES))) {
            println!("built without {}: budgets are those of the usual build", name.display());
            cargo.env_remove(name);
        }
        cargo.args(args).current_dir(root).stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
        let mut child = starts_alone(&mut cargo).map_err(|e| format!("cargo does not start: {e}"))?;
        let (lines, mut errors) = (BufReader::new(child.stdout.take().unwrap()), child.stderr.take().unwrap());
        let (tell, found) = channel();
        let root = root.to_owned();
        std::thread::spawn(move || {
            let mut made = Made::default();
            let as_they_come = lines.lines().map_while(Result::ok).flat_map(|l| made.what_may_begin(&root, &l)).try_for_each(|p| tell.send(p));
            as_they_come.and_then(|()| made.held.into_iter().try_for_each(|p| tell.send(p)))
        });
        let said = std::thread::spawn(move || {
            let mut said = vec![];
            _ = errors.read_to_end(&mut said);
            String::from_utf8_lossy(&said).into_owned()
        });
        Ok(Building { child, found, said })
    }
    pub fn found(&self) -> Vec<Program> {
        self.found.try_iter().collect()
    }
    pub fn is_over(&mut self) -> bool {
        matches!(self.child.try_wait(), Ok(Some(_)) | Err(_)) && self.said.is_finished()
    }
    pub fn stop(mut self) {
        if matches!(self.child.try_wait(), Ok(None)) {
            end_with_its_own(&mut self.child);
        }
    }
    pub fn end(mut self) -> Result<Vec<Program>, String> {
        while !self.is_over() {
            if is_asked_to_stop() {
                self.stop();
                return Err(STOPPED.into());
            }
            std::thread::sleep(LOOKS_EVERY);
        }
        let rest = self.found.iter().collect();
        let how = self.child.wait().map_err(|e| e.to_string())?;
        let said = self.said.join().unwrap_or_default();
        if !how.success() {
            return Err(format!("{said}\nthe tests do not compile"));
        }
        Ok(rest)
    }
}

#[derive(Default)]
struct Made {
    binaries: BTreeMap<PathBuf, usize>,
    held: Vec<Program>,
}
impl Made {
    fn what_may_begin(&mut self, root: &Path, line: &str) -> Vec<Program> {
        let Ok(said) = Json::parse(line) else { return vec![] };
        let is_binary = said.get("executable").text().is_some() && !matches!(said.at("profile.test"), Json::Bool(true)) && said.at("target.kind").list().iter().any(|k| k.text() == Some("bin"));
        if is_binary && let Some(folder) = said.get("manifest_path").text().and_then(|m| Path::new(m).parent()) {
            *self.binaries.entry(folder.to_owned()).or_default() += 1;
        }
        self.held.extend(program_of(root, &said));
        let (ready, held) = std::mem::take(&mut self.held).into_iter().partition(|p| !p.runs_binaries || self.binaries.get(&p.folder).is_some_and(|n| *n >= binaries_of(&p.folder)));
        self.held = held;
        ready
    }
}
fn binaries_of(folder: &Path) -> usize {
    folder.join("src/main.rs").is_file() as usize + std::fs::read_dir(folder.join("src/bin")).map_or(0, |all| all.count())
}

fn program_of(root: &Path, said: &Json) -> Option<Program> {
    let (Some(file), true) = (said.get("executable").text(), matches!(said.at("profile.test"), Json::Bool(true))) else { return None };
    let folder = Path::new(said.get("manifest_path").text().unwrap_or("")).parent().unwrap_or(root).to_owned();
    let krate = folder.file_name().unwrap_or_default().to_string_lossy().into_owned();
    let (kind, name) = (said.at("target.kind").list().first().and_then(Json::text).unwrap_or(""), said.at("target.name").text().unwrap_or(""));
    let name = match kind {
        "test" => format!("{krate}.{name}"),
        "bin" => format!("{krate}.main"),
        _ => format!("{krate}.lib"),
    };
    let source = said.at("target.src_path").text().unwrap_or("").into();
    let runs_binaries = kind == "test" && binaries_of(&folder) > 0;
    Some(Program { name, krate, folder, source, file: file.into(), runs_binaries })
}

pub fn build(root: &Path, which: &[String], profile: Option<&str>) -> Result<Vec<Program>, String> {
    let mut programs = Building::begin(root, which, profile)?.end()?;
    programs.sort_by(|a, b| a.name.cmp(&b.name));
    Ok(programs)
}

pub fn tests_of(program: &Program) -> Vec<String> {
    let said = Command::new(&program.file).args(["--list", "--format=terse"]).current_dir(&program.folder).stdin(Stdio::null()).output();
    let said = said.map(|o| String::from_utf8_lossy(&o.stdout).into_owned()).unwrap_or_default();
    said.lines().filter_map(|l| l.strip_suffix(": test")).map(|t| t.split(" - should panic").next().unwrap_or(t).to_owned()).collect()
}

pub fn cut(program: &Program, tests: Vec<String>, times: &Times) -> Vec<Part> {
    let is_alone = ALONE.contains(&&*program.name);
    let pieces_before = || times.parts.iter().filter(|(name, _)| name.strip_prefix(&*program.name).is_some_and(|rest| rest.starts_with('/'))).map(|t| t.1.worked).sum::<f64>();
    let whole = times.parts.get(&program.name).map_or_else(pieces_before, |t| t.worked);
    let whole = if whole > 0.0 { whole } else { UNKNOWN };
    let count = if is_alone { 1 } else { ((whole / MOST_WORK_OF_A_PART).ceil() as usize).clamp(1, tests.len().max(1)) };
    let mut by_time: Vec<(f64, String)> = tests.into_iter().map(|t| (times.of_test(&program.name, &t), t)).collect();
    by_time.sort_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    let mut pieces: Vec<(f64, Vec<String>)> = vec![(0.0, vec![]); count];
    for (time, test) in by_time {
        let least = (0..count).min_by(|a, b| pieces[*a].0.total_cmp(&pieces[*b].0)).unwrap_or(0);
        pieces[least].0 += time;
        pieces[least].1.push(test);
    }
    let all: f64 = pieces.iter().map(|p| p.0).sum::<f64>().max(1e-9);
    pieces.into_iter().filter(|p| !p.1.is_empty()).map(|(time, tests)| {
        let name = if count == 1 { program.name.clone() } else { format!("{}/{}", program.name, tests[0]) };
        let work = times.parts.get(&name).map_or(whole * time / all, |t| t.worked);
        Part { name, program: program.clone(), tests, about: vec![], is_whole: count == 1, is_ignored: false, is_alone, is_owed: false, work }
    }).collect()
}

pub fn cut_with_the_short_ones_together(program: &Program, tests: Vec<String>, times: &Times) -> Vec<Part> {
    const SHORT: f64 = 0.5;
    let (short, long): (Vec<String>, Vec<String>) = tests.iter().cloned().partition(|t| times.of_test(&program.name, t) <= SHORT);
    if ALONE.contains(&&*program.name) || short.is_empty() || long.is_empty() {
        return cut(program, tests, times);
    }
    let work = short.iter().map(|t| times.of_test(&program.name, t)).sum();
    let together = Part { name: format!("{}/the_short_tests", program.name), program: program.clone(), tests: short, about: vec![], is_whole: false, is_ignored: false, is_alone: false, is_owed: false, work };
    std::iter::once(together).chain(cut(program, long, times).into_iter().map(|p| Part { is_whole: false, ..p })).collect()
}

pub fn parts(programs: &[Program], times: &Times) -> Vec<Part> {
    let listed: BTreeMap<usize, Vec<String>> = dream_base::par::par_map(programs.len(), 1, |i| tests_of(&programs[i])).into_iter().enumerate().collect();
    let mut parts: Vec<Part> = programs.iter().zip(listed.into_values()).flat_map(|(p, tests)| cut(p, tests, times)).collect();
    parts.sort_by(|a, b| b.work.total_cmp(&a.work).then_with(|| a.name.cmp(&b.name)));
    parts
}

pub fn is_a_name(name: &str, parts: &[Part]) -> Result<(), String> {
    if parts.iter().any(|p| p.name.contains(name)) {
        return Ok(());
    }
    let have: Vec<&str> = parts.iter().filter(|p| p.tests.iter().any(|t| t.contains(name))).map(|p| &*p.name).collect();
    let hint = if have.is_empty() { "nor has a test".to_owned() } else { format!("it is in tests of {}", have.join(", ")) };
    Err(format!("no part has {name} in its name; {hint}"))
}

pub fn of_machine(parts: Vec<Part>, first: usize, last: usize, of: usize) -> Vec<Part> {
    let mut given = vec![0.0f64; of];
    parts.into_iter().filter(|p| {
        let least = (0..of).min_by(|a, b| given[*a].total_cmp(&given[*b])).unwrap_or(0);
        given[least] += p.work.max(0.1);
        (first..=last).contains(&(least + 1))
    }).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::times::Took;

    fn program(name: &str) -> Program {
        Program { name: name.into(), krate: "k".into(), folder: "k".into(), source: "k/a.rs".into(), file: "a".into(), runs_binaries: false }
    }

    fn some_parts() -> Vec<Part> {
        let mut times = Times::default();
        times.parts.insert("k.long".into(), Took { worked: 300.0, lasted: 100.0, cores: 4 });
        times.tests.insert("k.long@t3".into(), 50.0);
        let tests: Vec<String> = (0..20).map(|i| format!("t{i}")).collect();
        [cut(&program("k.long"), tests.clone(), &times), cut(&program("k.short"), tests, &times)].concat()
    }

    #[test]
    fn short_tests_do_not_wait_behind_long_ones() {
        let mut times = Times::default();
        times.parts.insert("k.lib".into(), Took { worked: 300.0, lasted: 100.0, cores: 4 });
        (0..8).for_each(|i| _ = times.tests.insert(format!("k.lib@long{i}"), 30.0));
        let tests: Vec<String> = (0..8).map(|i| format!("long{i}")).chain((0..60).map(|i| format!("short{i}"))).collect();
        let cut = cut_with_the_short_ones_together(&program("k.lib"), tests.clone(), &times);
        assert!(cut[0].tests.len() == 60 && cut[0].tests.iter().all(|t| t.starts_with("short")) && cut[0].work < 10.0, "{cut:?}");
        assert!(cut.iter().all(|p| !p.is_whole) && cut.iter().map(|p| p.tests.len()).sum::<usize>() == tests.len());
        assert_eq!(cut[0].left_out(), "k.lib/the_short_tests and 59 more tests (no time)");
        let names: std::collections::BTreeSet<_> = cut.iter().map(|p| &p.name).collect();
        assert_eq!(names.len(), cut.len());
    }

    #[test]
    fn a_test_waits_for_the_binaries_that_it_starts_though_cargo_tells_it_first() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap();
        let line = |krate: &str, kind: &str, name: &str, is_test: bool| {
            let written = |file: &str| format!("{:?}", root.join("crates").join(krate).join(file).to_str().unwrap());
            format!(r#"{{"reason":"compiler-artifact","manifest_path":{},"target":{{"kind":["{kind}"],"name":"{name}","src_path":{}}},"profile":{{"test":{is_test}}},"executable":"/made/{name}"}}"#, written("Cargo.toml"), written("a.rs"))
        };
        let mut made = Made::default();
        let mut begins = |line: String| made.what_may_begin(&root, &line).into_iter().map(|p| p.name).collect::<Vec<_>>();
        assert_eq!(begins(line("dream", "test", "edits", true)), Vec::<String>::new());
        assert_eq!(begins(line("base", "test", "leaving", true)), ["base.leaving"]);
        assert_eq!(begins(line("dream", "lib", "dream", true)), ["dream.lib"]);
        assert_eq!(begins(line("dreamfuzz", "bin", "dreamfuzz", false)), Vec::<String>::new());
        assert_eq!(begins(line("dreamfuzz", "test", "campaigns", true)), ["dreamfuzz.campaigns"]);
        assert_eq!(begins(line("dream", "bin", "dream", true)), ["dream.main"]);
        assert_eq!(begins(line("dream", "test", "budget", true)), Vec::<String>::new());
        assert_eq!(begins(line("dream", "bin", "dream", false)), ["dream.edits", "dream.budget"]);
        assert_eq!(begins(line("dream", "test", "small", true)), ["dream.small"]);
    }

    #[test]
    fn every_test_is_in_exactly_one_part() {
        let parts = some_parts();
        assert_eq!(parts.len(), 6);
        for name in ["k.long", "k.short"] {
            let mut tests: Vec<&String> = parts.iter().filter(|p| p.program.name == name).flat_map(|p| &p.tests).collect();
            tests.sort();
            tests.dedup();
            assert_eq!(tests.len(), 20);
        }
        let longest = parts.iter().find(|p| p.tests.contains(&"t3".to_owned())).unwrap();
        assert_eq!((longest.tests.len(), &*longest.name), (1, "k.long/t3"));
    }

    #[test]
    fn a_name_that_no_part_has_is_an_error() {
        let parts = some_parts();
        assert_eq!(is_a_name("k.long", &parts), Ok(()));
        assert_eq!(is_a_name("t3", &parts), Ok(()));
        assert_eq!(is_a_name("other", &parts), Err("no part has other in its name; nor has a test".into()));
        assert_eq!(is_a_name("t3", &cut(&program("k.short"), vec!["t3".into()], &Times::default())), Err("no part has t3 in its name; it is in tests of k.short".into()));
    }

    #[test]
    fn machines_together_have_every_part_once() {
        for of in 1..7 {
            let mut names: Vec<String> = (1..=of).flat_map(|k| of_machine(some_parts(), k, k, of)).map(|p| p.name).collect();
            names.sort();
            let mut all: Vec<String> = some_parts().into_iter().map(|p| p.name).collect();
            all.sort();
            assert_eq!(names, all);
        }
        assert_eq!(of_machine(some_parts(), 1, 3, 4).len() + of_machine(some_parts(), 4, 4, 4).len(), some_parts().len());
    }
}
