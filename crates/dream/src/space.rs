use dream_base::located::Located;
use crate::cli::{Cache, Command, Options};
use crate::driver::{self, Project, folder_of};
use crate::foreign;
use crate::format::write_whole;
use crate::modules::{Loaded, imports};
use crate::{EXIT_FAILURE, process, programs};
use dream_base::apple::Systems;
use dream_base::package::modules_below;
use dream_ast::Sheet;
use dream_base::{Diag, Hash128, SourceMap, StableHasher, StrongHasher};
use dream_base::packages::{Reach, Worlds, global_of_program};
use dream_cpu::CpuName;
use dream_obj::Target;
use dream_package::workspace::{Kind, root_around};
use dream_sema::APART as APART_IN_CHECKS;
use dream_thir::DefId;
use dream_package::{DESCRIPTION, Part, Workspace};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

pub const STEP: &str = "DREAM_STEP";
const BESIDE: &str = "DREAM_STEP_BESIDE";
pub const AGAIN: &str = "DREAM_STEPS_AGAIN";
const LOOKS: &str = "DREAM_STEP_LOOKS";
const NOTED: &str = "DREAM_STEP_NOTED";
const MOST_PLANS: usize = 4;
const TOGETHER: &str = "together ";
const APART: &str = "apart";
const IN_A_CIRCLE: &str = "E0725";
const TESTS: &str = " tests";
pub const PLAN_AGAIN: u8 = 75;
const NOT_BEGUN: u8 = 76;
static HAS_BEGUN: AtomicBool = AtomicBool::new(false);

pub struct Merged {
    pub space: Workspace,
    pub parts: Vec<Part>,
}

fn sources_of(space: &Workspace, p: &Part) -> PathBuf {
    space.root.join(&p.file).parent().unwrap_or(Path::new("")).to_owned()
}

impl Merged {
    pub fn with_parts(&self, key: Hash128) -> Hash128 {
        let mut h = StrongHasher::default();
        h.hash(key);
        self.parts.iter().for_each(|p| _ = h.str(&p.file));
        h.finish()
    }
    pub fn counted(&self) -> String {
        let programs = self.parts.iter().filter(|p| p.is_program()).count();
        let count = |n: usize, unit: &str| Some(format!("{n} {unit}{}", if n == 1 { "" } else { "s" })).filter(|_| n > 0);
        [count(self.parts.len() - programs, "package"), count(programs, "program")].into_iter().flatten().collect::<Vec<_>>().join(", ")
    }
    pub fn module_of(p: &Part) -> String {
        let stem = Path::new(&p.file).file_stem().and_then(|s| s.to_str()).unwrap_or("main");
        match p.kind {
            Kind::Program => format!("{stem}{}", global_of_program(&p.id())),
            Kind::Package => p.name.clone(),
        }
    }
    pub fn files(&self) -> Vec<(PathBuf, String)> {
        let mut out = vec![];
        for p in &self.parts {
            let root = self.space.root.join(&p.file);
            out.push((root, Merged::module_of(p)));
            if !p.is_program() {
                let sources = sources_of(&self.space, p);
                let below = modules_below(&sources).filter(|(m, _)| m.strip_prefix(&p.name[..]).is_some_and(|rest| rest.starts_with('.')));
                out.extend(below.map(|(m, f)| (f, m)));
            }
        }
        out
    }
    pub fn ledgers(&self) -> BTreeMap<PathBuf, Vec<String>> {
        let mut out: BTreeMap<PathBuf, Vec<String>> = BTreeMap::new();
        for p in &self.parts {
            let global = if p.is_program() { global_of_program(&p.id()) } else { p.name.clone() };
            out.entry(sources_of(&self.space, p)).or_default().push(global);
        }
        out
    }
    pub fn name(&self) -> String {
        if self.parts.len() == self.space.parts.len() {
            return "workspace".into();
        }
        let mut h = dream_base::StableHasher::default();
        self.parts.iter().for_each(|p| _ = h.str(&p.file).u64(p.is_program() as u64));
        format!("workspace-{:016x}", h.finish().0)
    }
    pub fn finds_apart(&self, found: &[(DefId, Diag)]) -> bool {
        HAS_BEGUN.store(true, Ordering::Relaxed);
        found.iter().any(|f| f.1.code == APART_IN_CHECKS)
    }
    pub fn note_apart(&self, o: &Options, found: &[(DefId, Diag)]) -> bool {
        if !self.finds_apart(found) {
            return false;
        }
        let all: BTreeSet<&str> = found.iter().filter(|f| f.1.code == APART_IN_CHECKS).filter_map(|f| f.1.msg.find('@').map(|at| &f.1.msg[at..])).collect();
        all.into_iter().filter_map(|g| self.part_of(g)).filter(|p| self.note(o, p, true)).count() > 0
    }
    fn note(&self, o: &Options, p: &Part, always: bool) -> bool {
        let known = Apart::read(&folder_of(o, &self.space.root));
        let (is_always, is_for_tests) = (always || known.has(&p.file), !always || known.has(&format!("{}{TESTS}", p.file)));
        match known.note(&p.file, is_always, is_for_tests) {
            Noted::Anew => true,
            Noted::Already => times_planned() < MOST_PLANS + self.space.parts.len(),
            Noted::Nowhere => false,
        }
    }
    pub fn is_apart_for_tests(&self, o: &Options, loaded: &Loaded, first_file: usize) -> bool {
        o.command == Command::Test && self.parts.len() > 1 && !o.target.is_wasm() && loaded.asts[first_file..].iter().any(|a| is_special(a, loaded))
    }
    pub fn note_tests_apart(&self, o: &Options, loaded: &Loaded, first_file: usize) -> bool {
        if !self.is_apart_for_tests(o, loaded, first_file) {
            return false;
        }
        let special = special_members(loaded, first_file);
        let packages = &loaded.sources.packages;
        let chosen = |n: &usize| Some(&packages.members[*n]).filter(|m| m.is_chosen).and_then(|m| self.part_of(&m.global));
        special.iter().filter(|n| **n < packages.members.len()).filter_map(chosen).filter(|p| self.note(o, p, false)).count() > 0
    }
    pub fn part_of(&self, global: &str) -> Option<&Part> {
        self.parts.iter().find(|p| if p.is_program() { global_of_program(&p.id()) == global } else { p.name == global })
    }
}

pub struct Step {
    name: String,
    title: Option<String>,
    merged: Option<Merged>,
    is_checked_only: bool,
    target: String,
}

pub struct Plan {
    steps: Vec<Step>,
    noted: String,
    left_out: Vec<String>,
}

impl Step {
    fn does(&self) -> (String, Vec<String>) {
        (self.name.clone(), self.merged.iter().flat_map(|m| &m.parts).map(Part::id).collect())
    }
}

fn is_command_for_all(c: Command) -> bool {
    matches!(c, Command::Build | Command::Test | Command::Check | Command::Fix)
}

fn whole(p: &Path) -> Option<PathBuf> {
    dream_base::system::whole(&Path::new(".").join(p)).ok()
}

fn with_target(o: &Options, name: &str, by: &Path) -> Result<Options, String> {
    let target = Target::from_name(name).ok_or_else(|| format!("{}: unknown target `{name}`; choose from {}", dream_base::system::shown(by).display(), Target::ALL.map(Target::name).join(", ")))?;
    let cpu = if o.cpu == CpuName::BASELINE || o.cpu == o.target.baseline_name() { target.baseline_name() } else { o.cpu };
    Ok(Options { target, cpu, ..o.clone() })
}

pub fn part_named<'s>(space: &'s Workspace, name: &str) -> Result<Option<&'s Part>, String> {
    let found: Vec<&Part> = space.parts.iter().filter(|p| p.name == name).collect();
    match &found[..] {
        [] => Ok(None),
        [one] => Ok(Some(one)),
        [a, b] if a.folder == b.folder && !a.is_loose() && !b.is_loose() => Ok(Some(b)),
        _ => Err(format!("`{name}` could be {}: write which one", found.iter().map(|p| format!("`{}`", dream_base::system::shown(&space.root.join(p.path_to_name_it())).display())).collect::<Vec<_>>().join(" or "))),
    }
}

pub fn are_members(names: &[std::ffi::OsString]) -> bool {
    let Ok(Some(space)) = Workspace::around(Path::new(""), true) else { return false };
    names.iter().all(|n| n.to_str().is_some_and(|n| space.parts.iter().any(|p| p.name == n)))
}

pub fn with_names(o: &Options) -> Result<Options, String> {
    let mut o = o.clone();
    let takes_names = is_command_for_all(o.command) || matches!(o.command, Command::Run | Command::Bench);
    let names: Vec<String> = match o.command {
        Command::Test if o.inputs.is_empty() => o.program_args.iter().map_while(|a| a.to_str().map(str::to_owned)).collect(),
        _ => o.inputs.iter().filter(|i| !i.located().exists()).filter_map(|i| i.to_str().map(str::to_owned)).collect(),
    };
    if !takes_names || names.is_empty() {
        return Ok(o);
    }
    let Some(space) = Workspace::around(Path::new(""), true)? else { return Ok(o) };
    let is_member = space.parts.iter().any(|p| !p.is_loose() && !p.folder.is_empty() && whole(&space.place(p)) == whole(Path::new("")));
    if is_member && o.command == Command::Test {
        return Ok(o);
    }
    let place = |p: &Part| space.root.join(p.path_to_name_it());
    match o.command {
        Command::Test if o.inputs.is_empty() => {
            for name in names {
                let Some(p) = part_named(&space, &name)? else { break };
                o.inputs.push(place(p));
                o.program_args.remove(0);
            }
        }
        _ => {
            for i in o.inputs.iter_mut().filter(|i| !i.located().exists()) {
                if let Some(p) = i.to_str().map(|n| part_named(&space, n)).transpose()?.flatten() {
                    *i = place(p);
                }
            }
        }
    }
    Ok(o)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Noted {
    Anew,
    Already,
    Nowhere,
}

pub struct Apart {
    path: PathBuf,
    lines: Vec<String>,
}
impl Apart {
    pub fn read(directory: &Path) -> Apart {
        let path = directory.join(APART);
        let lines = std::fs::read_to_string(path.located()).unwrap_or_default().lines().map(str::to_owned).collect();
        Apart { path, lines }
    }
    fn summary(&self) -> String {
        let mut h = StableHasher::default();
        self.lines.iter().for_each(|l| _ = h.str(l));
        format!("{:032x}", h.finish().0)
    }
    fn has(&self, line: &str) -> bool {
        self.lines.iter().any(|l| l == line)
    }
    fn holds(&self, p: &Part, command: Command) -> bool {
        self.has(&p.file) || command == Command::Test && self.has(&format!("{}{TESTS}", p.file))
    }
    pub fn note(mut self, file: &str, always: bool, for_tests: bool) -> Noted {
        let before = self.lines.clone();
        let line_of_tests = format!("{file}{TESTS}");
        self.lines.retain(|l| *l != file && *l != line_of_tests);
        if always {
            self.lines.push(file.to_owned());
        }
        if for_tests {
            self.lines.push(line_of_tests);
        }
        self.lines.sort();
        if self.lines == before {
            return Noted::Already;
        }
        let _ = std::fs::create_dir_all(self.path.parent().unwrap_or(Path::new("")));
        match write_whole(&self.path, &self.lines.iter().map(|l| format!("{l}\n")).collect::<String>()) {
            Ok(()) => Noted::Anew,
            Err(e) => {
                crate::diagnostics::failure(&format!("{file} has to be looked at alone, and that cannot be kept: {e}"));
                Noted::Nowhere
            }
        }
    }
}

fn is_member_itself(folder: &Path) -> bool {
    ["src/main.dream", "main.dream"].iter().any(|m| folder.join(m).located().is_file()) || dream_package::Manifest::read(folder).ok().flatten().is_some_and(|m| m.name.is_some())
}

struct Chosen {
    space: Workspace,
    parts: Vec<Part>,
}

fn is_same(a: &Path, b: &Path) -> bool {
    whole(a).is_some_and(|a| Some(a) == whole(b))
}

fn chosen(o: &Options, is_in_a_workspace: fn()) -> Result<Option<Chosen>, String> {
    let here = [PathBuf::new()];
    let inputs = if o.inputs.is_empty() { &here[..] } else { &o.inputs[..] };
    let is_file = |i: &Path| !i.as_os_str().is_empty() && !i.located().is_dir();
    let Some((root, manifest, _)) = root_around(&inputs[0])? else { return Ok(None) };
    if let [one] = inputs
        && (is_file(one) || !is_same(one, &root) && is_member_itself(one))
    {
        return Ok(None);
    }
    is_in_a_workspace();
    let space = Workspace::at(root, manifest, true)?;
    let mut parts: Vec<Part> = vec![];
    for i in inputs {
        let within = root_around(i)?.filter(|r| is_same(&r.0, &space.root)).map(|r| r.2);
        let within = within.ok_or_else(|| format!("{} does not belong to the workspace in {}", i.display(), space.root.join(DESCRIPTION).display()))?;
        let found: Vec<&Part> = if is_file(i) {
            let name = i.file_name().and_then(|n| n.to_str()).unwrap_or_default();
            let file = Path::new(&within).join(name);
            space.parts.iter().filter(|p| p.is_program() && (Path::new(&p.file) == file || p.file == within)).collect()
        } else {
            space.parts.iter().filter(|p| p.is_within(&within)).collect()
        };
        if found.is_empty() {
            let shown = if i.as_os_str().is_empty() { Path::new(".") } else { i };
            return Err(format!("there is no package and no program in {}: a package has a {DESCRIPTION} with a `[package]`, a program a `src/main.dream` or `main.dream`", shown.display()));
        }
        parts.extend(found.into_iter().cloned());
    }
    parts.sort_by(|a, b| (a.is_program(), &a.file).cmp(&(b.is_program(), &b.file)));
    parts.dedup_by(|a, b| a.kind == b.kind && a.file == b.file);
    Ok(Some(Chosen { space, parts }))
}

pub fn all_of(o: &Options) -> Result<Option<Merged>, String> {
    let Some(Chosen { space, parts }) = chosen(o, || {})? else { return Ok(None) };
    let apart = Apart::read(&folder_of(o, &space.root));
    Ok(Some(hosted(space, parts, o.target, &apart)).filter(|m| !m.parts.is_empty()))
}

pub fn home_of_document(file: &Path) -> Option<PathBuf> {
    let (root, _) = around_document(file)?;
    Some(root.join(DESCRIPTION))
}

fn hosted(space: Workspace, mut parts: Vec<Part>, target: Target, apart: &Apart) -> Merged {
    parts.retain(|p| p.target.as_ref().and_then(|t| Target::from_name(t)).is_none_or(|t| t.plain() == target.plain()) && !apart.holds(p, Command::Check));
    Merged { space, parts }
}

fn around_document(file: &Path) -> Option<(PathBuf, Merged)> {
    let file = dream_base::system::whole(file).unwrap_or_else(|_| file.to_owned());
    let (root, manifest, _) = root_around(file.parent()?).ok()??;
    let space = Workspace::at(root.clone(), manifest, true).ok()?;
    let all = space.parts.clone();
    let merged = hosted(space, all, Target::host(), &Apart::read(&root.join(".dream")));
    let within = whole(&root).and_then(|r| Some(file.strip_prefix(r).ok()?.to_owned()))?;
    let holds = |p: &Part| {
        let own = Path::new(&p.file);
        own == within || !p.is_loose() && own.parent().is_some_and(|sources| within.starts_with(sources))
    };
    if file.file_name().is_some_and(|n| n == "main.dream") || merged.space.parts.iter().any(|p| Path::new(&p.file) == within) {
        return merged.parts.iter().any(|p| Path::new(&p.file) == within).then_some((root, merged));
    }
    let nearest = merged.space.parts.iter().filter(|p| holds(p)).max_by_key(|p| p.file.matches('/').count())?;
    merged.parts.iter().any(|p| p.kind == nearest.kind && p.file == nearest.file).then_some((root, merged))
}

pub fn at_root(description: &Path) -> Option<Merged> {
    let folder = description.parent().filter(|_| description.file_name().is_some_and(|n| n == DESCRIPTION))?;
    let (root, manifest, _) = root_around(folder).ok()??;
    let apart = Apart::read(&root.join(".dream"));
    let space = Workspace::at(root, manifest, true).ok()?;
    let all = space.parts.clone();
    Some(hosted(space, all, Target::host(), &apart)).filter(|m| !m.parts.is_empty())
}

#[derive(Default)]
struct Said {
    target: Option<(String, PathBuf)>,
    systems: Systems,
}

fn said_at(file: &Path) -> Result<Said, String> {
    let mut said = Said::default();
    let folder = if file.located().is_dir() || file.as_os_str().is_empty() { file } else { file.parent().unwrap_or(Path::new("")) };
    for up in whole(folder).iter().flat_map(|w| w.ancestors()) {
        let Ok(text) = std::fs::read_to_string(up.join(DESCRIPTION).located()) else { continue };
        let Ok(m) = dream_package::Manifest::parse(&text) else { break };
        said.target = said.target.or_else(|| Some((m.target?, up.join(DESCRIPTION))));
        said.systems = said.systems.within(m.systems);
        said.systems.check().map_err(|e| format!("{}: {e}", dream_base::system::shown(&up.join(DESCRIPTION)).display()))?;
        if m.workspace.is_some() {
            break;
        }
    }
    Ok(said)
}

pub fn with_target_of_place(o: Options) -> Result<Options, String> {
    let asked = o.inputs.first().map_or(Path::new(""), |i| i);
    let is_a_module_to_test = o.command == Command::Test && asked.located().is_file() && asked.file_name().is_some_and(|n| n != "main.dream");
    let said = said_at(asked)?;
    let o = Options { systems: said.systems, ..o };
    let named = said.target.filter(|_| !o.target_given && !is_a_module_to_test && o.engine != crate::cli::Engine::Interpreter);
    match named {
        Some((target, by)) => with_target(&o, &target, &by),
        None => Ok(o),
    }
}

pub fn settle(o: Options) -> Result<Options, String> {
    if o.command.is_about_the_tool() {
        return Ok(o);
    }
    let mut o = with_names(&o)?;
    let mut made = None;
    match std::env::var(STEP) {
        Ok(step) => match step.strip_prefix(TOGETHER) {
            Some("") => return Ok(o),
            Some(target) => {
                let has_own = std::env::var_os(BESIDE).is_some();
                return with_target(&o, target, Path::new(DESCRIPTION)).map(|o| if has_own && o.command == Command::Test { Options { command: Command::Check, ..o } } else { o });
            }
            None => {
                if std::env::var_os(BESIDE).is_some() {
                    o.command = Command::Check;
                }
                let first = o.inputs.first().cloned().unwrap_or_default();
                let (root, manifest, _) = root_around(&first)?.unwrap_or_default();
                o.inputs = vec![root.join(&step)];
                if o.command == Command::Build {
                    let space = Workspace::at(root, manifest, true)?;
                    made = space.parts.iter().find(|p| p.is_program() && p.path_to_name_it() == step).cloned().map(|p| (space, p));
                }
            }
        },
        Err(_) if is_command_for_all(o.command) && chosen(&o, || {}).is_ok_and(|c| c.is_some()) => return Ok(o),
        Err(_) => {}
    }
    o = with_target_of_place(o)?;
    if let Some((space, p)) = made {
        let output = programs::output(&o, &space, &p);
        if let Some(folder) = output.parent() {
            std::fs::create_dir_all(folder).map_err(|e| format!("cannot make {}: {e}", folder.display()))?;
        }
        o.output = Some(output);
    }
    Ok(o)
}

pub fn plan(o: &Options) -> Result<Option<Plan>, String> {
    let step = std::env::var(STEP).ok();
    if !is_command_for_all(o.command) || o.of_packages || step.as_ref().is_some_and(|s| !s.starts_with(TOGETHER)) {
        return Ok(None);
    }
    let Some(Chosen { mut space, parts }) = chosen(o, dream_base::system::start_again_at_fixed_addresses)? else { return Ok(None) };
    let left_out = std::mem::take(&mut space.left_out);
    let apart = Apart::read(&folder_of(o, &space.root));
    let noted = apart.summary();
    let of_step = step.as_ref().map(|s| s[TOGETHER.len()..].to_owned());
    let mut groups: BTreeMap<String, Vec<Part>> = BTreeMap::new();
    for p in parts {
        if let Some(unknown) = p.target.as_ref().filter(|t| Target::from_name(t).is_none()) {
            with_target(o, unknown, &space.place(&p).join(DESCRIPTION))?;
        }
        let own = p.target.clone().filter(|t| o.target_given || of_step.is_some() || Target::from_name(t).is_none_or(|t| t.plain() != o.target.plain())).unwrap_or_default();
        if o.target_given && Target::from_name(&own).is_some_and(|t| t.plain() != o.target.plain()) {
            continue;
        }
        groups.entry(if o.target_given { String::new() } else { own }).or_default().push(p);
    }
    if groups.is_empty() {
        return Err(format!("nothing here is made for {}", o.target));
    }
    let has_own = groups.contains_key("");
    let (mut together, mut alone) = (vec![], vec![]);
    for (target, parts) in groups {
        if of_step.as_ref().is_some_and(|s| *s != target) {
            continue;
        }
        let is_checked_only = has_own && !target.is_empty() && o.command == Command::Test;
        let command = if is_checked_only { Command::Check } else { o.command };
        let (apart, parts): (Vec<Part>, Vec<Part>) = parts.into_iter().partition(|p| apart.holds(p, command));
        if !parts.is_empty() {
            let space = Workspace::at(space.root.clone(), space.manifest.clone(), true)?;
            together.push(Step { name: format!("{TOGETHER}{target}"), title: None, merged: Some(Merged { space, parts }), is_checked_only, target: target.clone() });
        }
        if of_step.is_none() {
            alone.extend(apart.into_iter().map(|p| Step { name: p.path_to_name_it(), title: Some(p.id()), merged: None, is_checked_only, target: target.clone() }));
        }
    }
    together.extend(alone);
    Ok(Some(Plan { steps: together, noted, left_out }))
}

fn said_by_all(parts: &[Part]) -> Systems {
    parts.first().map(|p| p.systems).filter(|s| parts.iter().all(|p| p.systems == *s)).unwrap_or_default()
}

pub fn is_a_step() -> bool {
    std::env::var_os(STEP).is_some()
}

pub fn run(o: &Options, mut plan: Plan) -> Result<ExitCode, String> {
    let left_out = std::mem::take(&mut plan.left_out);
    let result = run_all(o, plan);
    if !is_a_step() {
        left_out.iter().for_each(|what| crate::diagnostics::warning(what));
    }
    result
}

fn run_all(o: &Options, Plan { steps: mut all, mut noted, .. }: Plan) -> Result<ExitCode, String> {
    let is_a_step = is_a_step();
    if is_a_step && std::env::var(NOTED).is_ok_and(|n| n != noted) {
        return again();
    }
    if is_a_step || all.len() == 1 && all[0].merged.is_some() && all[0].target.is_empty() {
        let merged = if all.is_empty() { None } else { all.swap_remove(0).merged }.ok_or("there is nothing to do")?;
        let result = driver::compile(&Options { systems: said_by_all(&merged.parts), ..o.clone() }, Some(merged));
        return match result {
            Err(e) if is_a_step && !HAS_BEGUN.load(Ordering::Relaxed) => {
                crate::diagnostics::failure(&e);
                Ok(ExitCode::from(NOT_BEGUN))
            }
            result => result,
        };
    }
    crate::progress::stop();
    let program = std::env::current_exe().map_err(|e| format!("cannot find the compiler: {e}"))?;
    let (mut done, mut failed) = (vec![], vec![]);
    let mut times = times_planned();
    let mut told = None;
    'planned: loop {
        let changes = |step: &Step| step.merged.is_none() && !still_stands_alone(o, &program, step, times);
        if times < MOST_PLANS && all.iter().filter(|step| !done.contains(&step.does())).any(changes) {
            (all, noted) = planned_again(o)?;
            times += 1;
            continue;
        }
        for step in &all {
            if done.contains(&step.does()) {
                continue;
            }
            if let Some(title) = step.title.as_ref().filter(|t| told.as_ref() != Some(*t)) {
                println!("{title}");
                told = Some(title.clone());
            }
            let mut command = std::process::Command::new(&program);
            command.args(std::env::args_os().skip(1)).env(STEP, &step.name).env(NOTED, &noted).env(AGAIN, times.to_string());
            if all.len() > 1 {
                command.env(crate::progress::PART, format!("{}/{}", (done.len() + 1).min(all.len()), all.len()));
            }
            if step.is_checked_only {
                command.env(BESIDE, "1");
            }
            let status = dream_base::par::with_the_room_of_helpers(|| command.status()).map_err(|e| format!("cannot start {}: {e}", program.display()))?;
            if process::status_of(status) == PLAN_AGAIN as i32 {
                (all, noted) = planned_again(o)?;
                times += 1;
                continue 'planned;
            }
            if process::status_of(status) == NOT_BEGUN as i32 {
                return Ok(ExitCode::from(EXIT_FAILURE));
            }
            done.push(step.does());
            if !status.success() {
                failed.push(step.title.clone().unwrap_or_else(|| step.target.clone()));
            }
        }
        break;
    }
    let is_empty = failed.is_empty();
    failed.retain(|f| !f.is_empty());
    if !failed.is_empty() {
        println!("failed: {}", failed.join(", "));
    }
    Ok(if is_empty { ExitCode::SUCCESS } else { ExitCode::from(EXIT_FAILURE) })
}

fn planned_again(o: &Options) -> Result<(Vec<Step>, String), String> {
    let Plan { steps, noted, .. } = plan(o)?.ok_or("there is nothing to do")?;
    Ok((steps, noted))
}

pub fn again() -> Result<ExitCode, String> {
    if is_a_step() { Ok(ExitCode::from(PLAN_AGAIN)) } else { Err(process::start_over_as(AGAIN, &(times_planned() + 1).to_string())) }
}

fn times_planned() -> usize {
    std::env::var(AGAIN).ok().and_then(|n| n.parse().ok()).unwrap_or(0)
}

fn still_stands_alone(o: &Options, program: &Path, step: &Step, times: usize) -> bool {
    let Some(root) = around_first(o) else { return true };
    let mut command = std::process::Command::new(program);
    command.arg(Command::Check.name()).arg(&root).env(STEP, &step.name).env(LOOKS, "1").env(AGAIN, times.to_string());
    match &o.cache {
        Cache::At(folder) => _ = command.arg("--cache").arg(folder),
        Cache::Off => _ = command.arg("--no-cache"),
        Cache::Project => {}
    }
    if !step.target.is_empty() || o.target_given {
        command.arg(format!("--target={}", o.target.name()));
    }
    let nothing = std::process::Stdio::null;
    dream_base::par::with_the_room_of_helpers(|| command.stdin(nothing()).stdout(nothing()).stderr(nothing()).status()).is_ok_and(|s| process::status_of(s) != PLAN_AGAIN as i32)
}

fn around_first(o: &Options) -> Option<PathBuf> {
    let first = o.inputs.first().cloned().unwrap_or_default();
    Some(root_around(&first).ok()??.0).map(|r| if r.as_os_str().is_empty() { ".".into() } else { r })
}

fn stands_alone() -> bool {
    std::env::var(STEP).is_ok_and(|s| !s.starts_with(TOGETHER)) && times_planned() < MOST_PLANS
}

pub fn with_what_is_noted(o: &Options, project: &Project, key: Hash128) -> Hash128 {
    let Some(file) = project.part().filter(|_| stands_alone() && project.merged().is_none()) else { return key };
    let mut h = StrongHasher::default();
    h.hash(key);
    Apart::read(&folder_of(o, project.home())).lines.iter().filter(|l| l.strip_prefix(&file[..]).is_some_and(|rest| rest.is_empty() || rest == TESTS)).for_each(|l| _ = h.str(l));
    h.finish()
}

pub fn forget_what_cannot_be_read(o: &Options) -> bool {
    let Ok(project) = Project::locate(o) else { return false };
    std::env::var_os(LOOKS).is_some() && project.part().is_some_and(|file| Apart::read(&folder_of(o, project.home())).note(&file, false, false) != Noted::Nowhere)
}

fn is_special(a: &Sheet, loaded: &Loaded) -> bool {
    a.speaks_c || foreign::names_cores(a, &a.root, &loaded.sources)
}

type Imports<'a> = (&'a str, Vec<Vec<&'static str>>);
type Edges = BTreeSet<(usize, usize)>;

pub fn worlds(sources: &SourceMap, files: &[Imports]) -> (Worlds, Edges) {
    let packages = &sources.packages;
    let of_std: BTreeMap<String, u32> = files.iter().map(|f| f.0).filter(|m| m.starts_with("std.")).zip(packages.members.len() as u32..).map(|(m, n)| (m.to_owned(), n)).collect();
    let mut edges = BTreeSet::new();
    for (module, paths) in files {
        let Some(from) = of_std.get(*module).map(|n| *n as usize).or_else(|| packages.number_of(module)) else { continue };
        for path in paths {
            if path[0] == "std" {
                edges.extend((1..path.len()).rev().filter_map(|n| of_std.get(&path[..n + 1].join("."))).map(|to| (from, *to as usize)));
            } else if let Reach::Module(to) = packages.reach(module, path[0]) {
                edges.extend(packages.number_of(&to).map(|to| (from, to)));
            }
        }
    }
    edges.retain(|e| e.0 != e.1);
    (Worlds::new(packages.members.len(), of_std, &edges), edges)
}

fn worlds_of(loaded: &Loaded, first_file: usize) -> (Worlds, Edges) {
    let files: Vec<Imports> = loaded.asts[first_file..].iter().filter_map(|a| Some((&loaded.sources.files.get(a.file.0.0 as usize)?.module[..], imports(a, &a.root)))).collect();
    worlds(&loaded.sources, &files)
}

pub fn know_imports(loaded: &mut Loaded, first_file: usize) -> Option<Diag> {
    let (worlds, edges) = worlds_of(loaded, first_file);
    let packages = loaded.sources.packages.clone();
    loaded.sources.worlds = Arc::new(worlds);
    let mut uses = vec![vec![]; packages.members.len()];
    edges.iter().filter(|e| e.0.max(e.1) < packages.members.len()).for_each(|(from, to)| uses[*from].push((String::new(), *to)));
    let around = dream_package::circle(&uses)?;
    let name = |m: usize| format!("`{}`", packages.members[m].name);
    let next = &packages.members[around[1]].name;
    let place = loaded.asts[first_file..].iter().filter(|a| loaded.sources.files.get(a.file.0.0 as usize).and_then(|f| packages.number_of(&f.module)) == Some(around[0])).find_map(|a| {
        a.root.iter().find_map(|i| match &a.items[*i].kind {
            dream_ast::ItemKind::Use(tree) => a.idents[tree.path].first().filter(|first| first.sym.as_str() == next).map(|first| first.span),
            _ => None,
        })
    });
    let way: Vec<String> = around.iter().map(|m| name(*m)).collect();
    let d = Diag::error(IN_A_CIRCLE, place.unwrap_or(dream_base::Span::NONE), format!("these packages depend on each other in a circle: {}", way.join(" -> ")));
    Some(d.note("put what they share into a package of its own"))
}

fn special_members(loaded: &Loaded, first_file: usize) -> BTreeSet<usize> {
    let sources = &loaded.sources;
    let member = |a: &Sheet| sources.files.get(a.file.0.0 as usize).and_then(|f| sources.packages.number_of(&f.module));
    let edges = worlds_of(loaded, first_file).1;
    let mut special: BTreeSet<usize> = loaded.asts[first_file..].iter().filter(|a| is_special(a, loaded)).filter_map(member).collect();
    loop {
        let more: Vec<usize> = edges.iter().filter(|(from, to)| special.contains(to) && !special.contains(from)).map(|e| e.0).collect();
        if more.is_empty() {
            return special;
        }
        special.extend(more);
    }
}

pub fn look_again(o: &Options, project: &Project, known: &dream_sema::Known, loaded: &Loaded, first_file: usize) -> bool {
    if !stands_alone() || project.merged().is_some() || !matches!(o.command, Command::Check | Command::Test) {
        return false;
    }
    let Some(file) = project.part() else { return false };
    let always = known.reaches_outside(&loaded.sources);
    let of_tests = loaded.asts[first_file..].iter().any(|a| is_special(a, loaded));
    match Apart::read(&folder_of(o, project.home())).note(&file, always, of_tests) {
        Noted::Anew => true,
        Noted::Already => !always && !of_tests,
        Noted::Nowhere => false,
    }
}
