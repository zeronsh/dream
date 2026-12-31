use dream_base::located::Located;
use crate::own_program;
use crate::programs::Programs;
use crate::analysis::{Texts, module_name, program_around};
use crate::damage::Damage;
use crate::cli::{as_programs_write_it, Cache, Command, Emit, Engine, Options, Style};
use crate::coverage::Coverage;
use crate::cached;
use crate::library::{Library, cache_directory};
use crate::modules::{Loaded, Loader, Partly, Stamp, each_once, fewest, package_of};
use crate::timing::Timings;
use crate::front::{self, Judge, Judged};
use crate::state::{Found, Generated, Loading, Lowered, Made, State};
use crate::{debugger, packages, progress, EXIT_FAILURE, EXIT_INTERNAL, api, apk, bench, bundle, checks, compare, diagnostics, fallback, fingerprint, fix, foreign, format, generate, header, highlight, interpret, lsp, manage, process, proofs, query, rebuild, reduce, rights, space, state, tested, trust, web};
use crate::packages::Access;
use crate::space::Merged;
use dream_base::image::{self, Zone};
use dream_base::package::modules_below;
use dream_base::system::FORKS;
use dream_base::unread::{NotChecked, Unread};
use dream_base::{Diag, Hash128, SourceMap, Span, StableHasher, Symbol};
use dream_obj::{Form, Os, Target};
use dream_prove::ledger::{Ledger, Seen};
use dream_prove::trails::Trails;
use dream_sema::uses::Uses;
use dream_store::{Kind, Store};
use dream_thir::DefId;
use std::ffi::OsString;
use std::mem::ManuallyDrop;
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::process::ExitCode;
use std::time::{Duration, SystemTime};

pub struct Project {
    file: PathBuf,
    module: String,
    pub modules_root: PathBuf,
    directory: PathBuf,
    name: String,
    pub std: Option<PathBuf>,
    is_package: bool,
    place: Option<PathBuf>,
    merged: Option<Merged>,
}

fn home_of(modules_root: &Path) -> Result<(PathBuf, Option<String>), String> {
    let folder = package_of(modules_root);
    Ok(match dream_package::workspace::root_around(folder)? {
        Some((root, _, within)) => (root, Some(within)),
        None => (folder.to_owned(), None),
    })
}

pub fn cache_of(o: &Options, directory: &Path) -> Option<PathBuf> {
    match &o.cache {
        Cache::Project => Some(directory.join(".dream")),
        Cache::At(d) => Some(d.clone()),
        Cache::Off => None,
    }
}

pub fn store_of(o: &Options, directory: &Path) -> Option<Store> {
    let identity = dream_store::compiler_identity()?;
    let of_user = (o.cache == Cache::Project).then(cache_directory).flatten().and_then(|c| Store::of_user(&c.join("store"), identity));
    of_user.or_else(|| Some(Store::open(cache_of(o, directory)?.join("store").located().into_owned(), identity)))
}

pub fn folder_of(o: &Options, root: &Path) -> PathBuf {
    cache_of(o, root).unwrap_or_else(|| root.join(".dream"))
}

fn below(folder: &Path) -> String {
    let is_part = |f: &Path| is_package(f) || ["src/main.dream", "main.dream"].iter().any(|m| f.join(m).located().is_file());
    let listed = |f: &Path| dream_base::package::listed(packages::root_of(f)).unwrap_or_default().into_iter().filter_map(|n| n.strip_suffix('/').filter(|n| !dream_package::manifest::is_skipped(n)).map(str::to_owned)).collect::<Vec<_>>();
    let holds = |top: &String| {
        let top = folder.join(top);
        is_part(&top) || listed(&top).iter().any(|n| is_part(&top.join(n)))
    };
    let found: Vec<String> = listed(folder).into_iter().filter(holds).map(|n| format!("\"{n}\"")).collect();
    if found.is_empty() {
        return String::new();
    }
    format!("; to work on all packages and programs below it at once, make it a workspace: a `{}` with\n\n  [workspace]\n  members = [{}]\n", folder.join(dream_package::DESCRIPTION).display(), found.join(", "))
}

fn is_std(directory: &Path) -> bool {
    ["prelude.dream", "traits.dream"].iter().all(|f| directory.join(f).located().is_file())
}

impl Project {
    pub fn locate(o: &Options) -> Result<Project, String> {
        let folder = match &o.inputs[..] {
            [] => Some(Path::new("")),
            [one] if one.located().is_dir() && !is_std(one) => Some(&**one),
            _ => None,
        };
        if let Some(folder) = folder.filter(|f| !["src/main.dream", "main.dream"].iter().any(|m| f.join(m).located().is_file()))
            && let Some(root) = packages::root_module(folder)?
        {
            return Project::around(root.parent().unwrap_or(Path::new("")), &root).map(|p| Project { is_package: true, std: std::env::var_os("DREAM_STD").map(PathBuf::from), ..p });
        }
        let file = match &o.inputs[..] {
            [] if !Path::new("src/main.dream").located().is_file() && Path::new("main.dream").located().is_file() => PathBuf::from("main.dream"),
            [] => PathBuf::from("src/main.dream"),
            [one] if is_std(one) => one.join("prelude.dream"),
            [one] if one.located().is_dir() && !one.join("src/main.dream").located().is_file() && one.join("main.dream").located().is_file() => one.join("main.dream"),
            [one] if one.located().is_dir() => one.join("src/main.dream"),
            [one] => one.clone(),
            _ => return Err(format!("`dream {}` takes one root file", o.command.name())),
        };
        if !file.located().is_file() {
            return Err(format!("{} does not exist{}", file.display(), folder.map_or(String::new(), below)));
        }
        let modules_root = file.parent().unwrap_or(Path::new("")).to_owned();
        let project = Project::around(&modules_root, &file)?;
        if let Some(std) = &project.std {
            diagnostics::std_is_at(&std.located().canonicalize().unwrap_or(std.clone()), *std != project.modules_root);
        }
        Ok(if project.std.as_ref() == Some(&project.modules_root) { project } else { project.in_its_program() })
    }
    fn in_its_program(self) -> Project {
        let around = |file: &Path| {
            let root = program_around(file, || std::fs::read_to_string(self.file.located()).unwrap_or_default()).or_else(|| packages::root_around(file))?;
            let modules_root = root.parent()?.to_owned();
            let module = module_name(&modules_root, file);
            Some((modules_root, module))
        };
        let within = |p: &Path| p.components().all(|c| c != Component::ParentDir);
        let found = Some(&self.file).filter(|f| within(f)).and_then(|f| around(f)).or_else(|| around(&dream_base::system::whole(&self.file).ok()?));
        match found {
            Some((modules_root, module)) => Project { directory: home_of(&modules_root).map_or_else(|_| package_of(&modules_root).to_owned(), |h| h.0), modules_root, module, ..self },
            None => self,
        }
    }
    pub fn around(modules_root: &Path, file: &Path) -> Result<Project, String> {
        let (file, modules_root) = (crate::modules::proven_by(file).unwrap_or_else(|| file.to_owned()), modules_root.to_owned());
        let module = file.file_stem().and_then(|s| s.to_str()).ok_or("the root file needs a name")?.to_owned();
        let std = Some(modules_root.clone()).filter(|d| is_std(d)).or_else(|| std::env::var_os("DREAM_STD").map(PathBuf::from));
        let (directory, within) = home_of(&modules_root)?;
        let named = dream_base::system::whole(&Path::new(".").join(package_of(&modules_root))).ok().and_then(|d| Some(d.file_name()?.to_str()?.to_owned()));
        let name = if module == "main" { named.unwrap_or_else(|| module.clone()) } else { module.clone() };
        let place = within.map(|w| if module == "main" { PathBuf::from(w) } else { Path::new(&w).join(format!("{module}.dream")) });
        Ok(Project { file, module, modules_root, directory, name, std, is_package: false, place, merged: None })
    }
    pub fn of_all(merged: Merged) -> Project {
        let root = merged.space.root.clone();
        Project { file: root.join(dream_package::DESCRIPTION), module: String::new(), modules_root: root.clone(), directory: root, name: merged.name(), std: None, is_package: false, place: None, merged: Some(merged) }
    }
    pub fn home(&self) -> &Path {
        &self.directory
    }
    pub fn merged(&self) -> Option<&Merged> {
        self.merged.as_ref()
    }
    pub fn ledgers(&self) -> Vec<PathBuf> {
        match &self.merged {
            Some(m) => m.ledgers().into_keys().map(|f| f.join("dream.assume")).collect(),
            None => vec![self.modules_root.join("dream.assume")],
        }
    }
    pub fn loader(&self, loaded: Loaded, access: Access, texts: &Texts) -> Result<Loader, String> {
        let loader = Loader::new(&self.modules_root, self.std.clone(), loaded).with_packages(access);
        Ok(match &self.merged {
            Some(m) => loader.within(packages::merged(m, access, texts)?),
            None => loader,
        })
    }
    pub fn part(&self) -> Option<String> {
        let within = dream_package::workspace::root_around(package_of(&self.modules_root)).ok()??.2;
        let file = self.file.strip_prefix(package_of(&self.modules_root)).ok()?;
        Some(dream_base::system::shown(&Path::new(&within).join(file)).to_str()?.to_owned())
    }
    pub fn files(&self, o: &Options) -> Result<Vec<(PathBuf, String)>, String> {
        if let Some(m) = &self.merged {
            return Ok(m.files());
        }
        if self.is_package {
            let own = (self.file.clone(), self.module.clone());
            let below = modules_below(&self.modules_root).filter(|(m, _)| m.strip_prefix(&self.module[..]).is_some_and(|rest| rest.starts_with('.')));
            return Ok(std::iter::once(own).chain(below.map(|(m, f)| (f, m))).collect());
        }
        let Some(std) = self.std.as_ref().filter(|d| **d == self.modules_root) else { return Ok(vec![(self.file.clone(), self.module.clone())]) };
        let mut files = if o.inputs.iter().any(|i| i.located().is_dir()) {
            let entries = std::fs::read_dir(std.located()).map_err(|e| format!("cannot read {}: {e}", std.display()))?;
            entries.flatten().map(|e| std.join(e.file_name())).filter(|p| p.extension().is_some_and(|e| e == "dream")).collect()
        } else {
            vec![self.file.clone()]
        };
        files.sort();
        Ok(files.into_iter().map(|f| (f.clone(), format!("std.{}", f.file_stem().unwrap_or_default().display()))).collect())
    }
    pub fn reads_std(&self, o: &Options) -> bool {
        o.check_all || o.check_proofs || self.std.is_some() || std::env::var_os("DREAM_STD").is_some()
    }
    pub fn cache_directory(&self, o: &Options) -> Option<PathBuf> {
        if self.std.is_some() && o.cache == Cache::Project { None } else { cache_of(o, &self.directory) }
    }
    pub fn states(&self, o: &Options) -> Option<PathBuf> {
        let own = self.cache_directory(o)?;
        Some((o.cache == Cache::Project).then(|| cached::states_of(&self.directory)).flatten().unwrap_or(own))
    }
    pub fn store(&self, o: &Options) -> Option<Store> {
        self.cache_directory(o).and_then(|_| store_of(o, &self.directory))
    }
    pub fn is_of_all(&self) -> bool {
        self.merged.is_some() || self.place.is_some()
    }
    fn folder_of_its_own(&self, o: &Options) -> PathBuf {
        let mut h = StableHasher::default();
        let mut is_told = false;
        let mut tell = |bytes: &[u8]| {
            h.bytes(bytes);
            is_told = true;
        };
        let whole = |path: &Path| dream_base::system::whole(&Path::new(".").join(path)).unwrap_or_else(|_| path.to_owned());
        if matches!(o.cache, Cache::At(_)) {
            tell(whole(&self.directory).as_os_str().as_encoded_bytes());
        }
        let within = match (&self.place, self.file.strip_prefix(&self.directory)) {
            (Some(place), _) => place.clone(),
            (None, Ok(file)) => file.parent().filter(|p| self.module != "main" || *p != Path::new("src")).unwrap_or(Path::new("")).to_owned(),
            (None, Err(_)) => {
                tell(whole(&self.file).as_os_str().as_encoded_bytes());
                PathBuf::new()
            }
        };
        fingerprint::what_makes_it_another_program(o).iter().for_each(|part| tell(part.as_bytes()));
        let within: PathBuf = within.components().filter(|c| matches!(c, Component::Normal(_))).collect();
        if is_told { within.join(format!("{:016x}", h.finish().0)) } else { within }
    }
    pub fn output(&self, o: &Options) -> PathBuf {
        let suffix = match o.target {
            _ if o.engine == Engine::Interpreter => "",
            t if t.is_wasm() => "wasm",
            t if t.os == Os::Windows => "exe",
            _ => "",
        };
        match (&o.output, self.cache_directory(o)) {
            (Some(out), _) => bundle::program_in(o, out.clone()),
            (None, Some(cache)) if o.command != Command::Build || self.merged.is_some() => cache.join(if o.fuzz { "fuzzing" } else if o.orders { "orders" } else if o.coverage { "coverage" } else { o.command.name() }).join(self.folder_of_its_own(o)).join(&self.name).with_added_extension(suffix),
            (None, None) if o.command != Command::Build => process::passing_place(&self.name).with_added_extension(suffix),
            (None, _) => PathBuf::from(&self.name).with_added_extension(suffix),
        }
    }
}

pub fn run(o: &Options) -> Result<ExitCode, String> {
    progress::begin(o);
    let result = run_command(o);
    progress::stop();
    result
}

fn run_command(o: &Options) -> Result<ExitCode, String> {
    match o.command {
        Command::Clean => cached::clean(o),
        Command::Fmt => format::run(o),
        Command::Reduce => reduce::run(o),
        Command::Api => api::run(o),
        Command::Query => query::run(o),
        Command::Trust => trust::run(o),
        Command::New => manage::new(o),
        Command::Add => manage::alone(|| manage::add(o)),
        Command::Remove => manage::alone(|| manage::remove(o)),
        Command::Update => manage::alone(|| manage::update(o)),
        Command::Compare => compare::run(o),
        Command::Highlight => highlight::run(o),
        Command::Lsp => lsp::run(),
        _ => match space::plan(o)? {
            Some(steps) => space::run(o, steps),
            None if o.inputs.len() > 1 && o.inputs.iter().all(|f| is_package(f)) => each_package(o),
            None => compile(o, None),
        },
    }
}

pub fn is_package(folder: &Path) -> bool {
    folder.join(dream_package::DESCRIPTION).located().is_file()
}

fn each_package(o: &Options) -> Result<ExitCode, String> {
    progress::stop();
    let program = std::env::current_exe().map_err(|e| format!("cannot find the compiler: {e}"))?;
    let mut failed = vec![];
    for folder in &o.inputs {
        println!("{}", folder.display());
        let others = |a: &std::ffi::OsString| o.inputs.iter().any(|f| f != folder && f.as_os_str() == a);
        let status = std::process::Command::new(&program).args(std::env::args_os().skip(1).filter(|a| !others(a))).status().map_err(|e| format!("cannot start {}: {e}", program.display()))?;
        if !status.success() {
            failed.push(folder.display().to_string());
        }
    }
    if failed.is_empty() {
        return Ok(ExitCode::SUCCESS);
    }
    println!("failed: {}", failed.join(", "));
    Ok(ExitCode::from(EXIT_FAILURE))
}

pub fn is_same_file(a: &Path, b: &Path) -> bool {
    dream_base::system::whole(a).ok().is_some_and(|a| dream_base::system::whole(b).is_ok_and(|b| a == b))
}

fn is_made_by_a_compiler(file: &Path) -> bool {
    let mut head = vec![];
    let _ = std::fs::File::open(file.located()).and_then(|f| std::io::Read::read_to_end(&mut std::io::Read::take(f, 8), &mut head));
    head.is_empty() || [&b"\x7fELF"[..], b"MZ", b"\xcf\xfa\xed\xfe", b"\xca\xfe\xba\xbe", b"\0asm", b"!<arch>", b"PK"].iter().any(|m| head.starts_with(m))
}

pub fn check_that_no_source_is_lost(o: &Options, source: &Path, output: &Path) -> Result<(), String> {
    if !output.located().is_file() {
        return Ok(());
    }
    if output.extension().is_some_and(|e| e == "dream") || is_same_file(source, output) {
        return Err(format!("{} is a source, and the result would take its place: name another file with `-o`", output.display()));
    }
    if o.output.is_none() && o.command == Command::Build && !is_made_by_a_compiler(output) {
        return Err(format!("{} exists already and is no program, and the result would take its place: name another file with `-o`", output.display()));
    }
    Ok(())
}

pub fn serves_a_page(o: &Options) -> bool {
    o.command == Command::Run && !o.no_run && web::is_for(o)
}

pub fn compile(o: &Options, merged: Option<Merged>) -> Result<ExitCode, String> {
    if serves_a_page(o) {
        generate::check_target(o)?;
        progress::stop();
        return web::run(o);
    }
    if o.command == Command::Fix && !fix::is_watched() && refresh_asked().1.is_none() {
        progress::stop();
        return fix::watch();
    }
    let mut timings = Timings::start(o.time);
    let counted = merged.as_ref().map(|m| (m.space.root.clone(), true, m.counted()));
    let project = match merged {
        Some(m) => Ok(Project::of_all(m)),
        None => Project::locate(o),
    };
    let (home, is_of_all, name) = counted.unwrap_or_else(|| project.as_ref().map(|p| (p.home().to_owned(), p.is_of_all(), p.name.clone())).unwrap_or_default());
    let result = compile_timed(o, project, &mut timings);
    if !matches!(result, Ok(Built::Apart)) {
        progress::stop();
    }
    if o.command == Command::Fix && refresh_asked().1.is_none() && !matches!(result, Ok(Built::Apart)) {
        fix::tell(&home, result.is_ok());
    }
    if matches!(result, Ok(Built::Apart)) || result.is_err() && space::forget_what_cannot_be_read(o) {
        return space::again();
    }
    diagnostics::release();
    if matches!(&result, Ok(made) if !matches!(made, Built::Nothing)) {
        fallback::tell();
    }
    if o.time {
        eprint!("{}", timings.table());
    }
    diagnostics::summarize();
    let result = result?;
    foreign::add_folders_of_libraries(o);
    match (result, o.command) {
        (Built::Program(program), Command::Bench) => {
            progress::before_running();
            let ended = bench::run(&program.path, &o.program_args);
            process::forget_program(o, &program.path);
            ended
        }
        (Built::Program(program), Command::Run | Command::Test) if !o.no_run => {
            progress::before_running();
            if o.command == Command::Test {
                tell_tests(o, &home);
            }
            if is_of_all {
                return tested::run(o, &home, &program.path);
            }
            debugger::run(o, &program.path)
        }
        (Built::Counted(status), _) => Ok(status),
        (Built::Nothing | Built::Apart, _) => Ok(ExitCode::from(if diagnostics::found_internal_error() { EXIT_INTERNAL } else { EXIT_FAILURE })),
        (built, _) => {
            let made = match &built {
                Built::Program(made) => Some(&made.path),
                Built::Library(made) => made.first().map(|m| &m.path),
                _ => None,
            };
            progress::finish(o, &name, made.map(|m| &**m));
            Ok(fallback::as_told(ExitCode::SUCCESS))
        }
    }
}

fn tell_tests(o: &Options, home: &Path) {
    progress::tell_tests(o);
    if o.diagnostics == Some(Style::Json) {
        unsafe { std::env::set_var("DREAM_JSON", "1") };
    }
    if let Some(jobs) = o.jobs {
        unsafe { std::env::set_var("DREAM_JOBS", jobs.to_string()) };
    }
    let found = o.corpus.clone().or_else(|| Some(cache_of(o, home)?.join("fuzz")));
    if let Some(directory) = found {
        unsafe { std::env::set_var("DREAM_CORPUS", as_programs_write_it(&directory)) };
    }
}

pub fn given_stamps(files: &[(PathBuf, String)]) -> Vec<Stamp> {
    if files.len() < 2 {
        return files.iter().map(|f| Stamp::of(&f.0)).collect();
    }
    let folders: std::collections::BTreeSet<&Path> = files.iter().filter_map(|f| f.0.parent()).collect();
    folders.into_iter().chain(files.iter().map(|f| f.0.as_path())).map(Stamp::of).collect()
}

pub enum Built {
    Program(Stamp),
    Library(Vec<Stamp>),
    Printed,
    Counted(ExitCode),
    Programs(Vec<Stamp>),
    Apart,
    Nothing,
}

fn compile_timed(asked: &Options, project: Result<Project, String>, timings: &mut Timings) -> Result<Built, String> {
    let builds_programs = project.as_ref().is_ok_and(|p| p.merged().is_some()) && asked.command == Command::Build;
    let as_check;
    let o = if builds_programs {
        as_check = Options { command: Command::Check, output: None, builds_each: true, ..asked.clone() };
        &as_check
    } else {
        asked
    };
    if !matches!(o.command, Command::Check | Command::Expand | Command::Fix) {
        generate::check_target(o)?;
    }
    let mut project = project?;
    if o.of_packages {
        project.name += "-packages";
    }
    let output = project.output(o);
    if !builds_programs && matches!(o.command, Command::Build | Command::Run | Command::Test | Command::Bench) {
        check_that_no_source_is_lost(o, &project.file, &output)?;
    }
    let mut store = project.store(o);
    let began = now();
    let asks_for = |key: Hash128| project.merged().map_or_else(|| space::with_what_is_noted(o, &project, key), |m| m.with_parts(key));
    let build_key = if project.cache_directory(o).is_some() && o.emit.is_empty() && o.engine != Engine::Interpreter && !o.count_checks && !o.coverage && !o.validate && o.command != Command::Expand { fingerprint::build_key(o, &project.file, &output).map(asks_for) } else { None };
    let programs_key = build_key.filter(|_| builds_programs).and_then(|_| fingerprint::build_key(asked, &project.file, asked.output.as_deref().unwrap_or(Path::new("")))).map(asks_for);
    let keys: Vec<Hash128> = build_key.into_iter().chain(programs_key).collect();
    let programs = project.merged().filter(|_| builds_programs).map(|merged| Programs { o: asked, merged });
    let (always, refresh) = refresh_asked();
    if let (Some(from), Some(key), None) = (&store, if builds_programs { programs_key } else { build_key }, &refresh)
        && let Some((shown, made, settled)) = fingerprint::current(from, key, began)
        && (o.command != Command::Fix || shown.text.is_empty())
        && (shown.failed || !own_program::is_started(o) || made.as_ref().is_some_and(|m| own_program::hold(o, m)))
    {
        progress::all_was_known();
        diagnostics::show_again(&shown);
        if let Some(data) = settled {
            from.put(key, &data);
            keep(store.take().expect("it was asked"), false);
        }
        programs.iter().for_each(|p| p.tell(0));
        return Ok(match (o.command, shown.failed) {
            (_, true) => Built::Nothing,
            (Command::Check | Command::Fix, _) => Built::Printed,
            _ => {
                let made = made.unwrap_or_else(|| Stamp::of(&output));
                own_program::clear_beside(&output, &made.path);
                Built::Program(made)
            }
        });
    }
    let program_keys = match o.command {
        Command::Build | Command::Run if !builds_programs && build_key.is_some() && !foreign::is_library(o.target, &output) && !apk::is_app(o) => [tells_of_the_rest(o), !tells_of_the_rest(o)].map(|tells| fingerprint::key_of_the_program(o, &project.file, tells).map(asks_for)),
        _ => [None, None],
    };
    if let (Some(from), Some(key), Some(shared), None) = (&store, build_key, program_keys[0], &refresh)
        && let Some((shown, program, data)) = fingerprint::made_by_another(from, shared)
    {
        let made = program.and_then(|image| generate::write_where_it_belongs(o, &output, &image).ok());
        if let Some(data) = if shown.failed { Some(data) } else { made.as_ref().and_then(|made| fingerprint::with_program(&data, made)) } {
            progress::all_was_known();
            diagnostics::show_again(&shown);
            from.put(key, &data);
            keep(store.take().expect("it was asked"), false);
            return Ok(made.map_or(Built::Nothing, Built::Program));
        }
    }

    let files = if o.of_packages { vec![] } else { project.files(o)? };
    let stamps_of_given = given_stamps(&files);
    let root = Stamp::of(&project.file);
    let texts = Texts::default();
    let mut library = if project.reads_std(o) { Library::default() } else { timings.phase("std", Library::for_a_program)? };
    timings.note(library.missed.take());
    let state_key = || {
        let of_user = project.states(o).filter(|d| cached::are_of_user(d));
        match of_user.and_then(|_| cached::within(&project.directory)) {
            Some(here) => fingerprint::key_from(o, &here, &project.file, &output).map(asks_for),
            None => build_key,
        }
    };
    let modes = || {
        let is_shared = FORKS && !builds_programs && project.merged().is_none() && !foreign::is_library(o.target, &output) && !apk::is_app(o);
        cached::within(&project.directory).filter(|_| is_shared).and_then(|here| fingerprint::key_of_all_modes(o, &here, &project.file)).map(asks_for)
    };
    let place = library.made.zip(build_key.and_then(|_| state_key())).zip(project.states(o)).filter(|_| !o.fuzz && !o.orders && !o.leaks && !o.of_packages && !o.target.is_wasm() && !fallback::is_careful() && (o.engine == Engine::Fast || generate::opt_options(o).are_plain())).and_then(|((made, key), directory)| state::Place::new(&directory, key, modes(), made)).map(|p| p.or_of_other_trees(&files));
    let mut ledgers = project.ledgers();
    let next = refresh.as_ref().zip(place.as_ref()).and_then(|(_, place)| place.fill(process::input_as_file()));
    let (output, ledger_kept) = match &refresh {
        Some(_) => (PathBuf::from(process::NOWHERE), None),
        None => (output, Some(Recorded { project: &project, is_kept: !o.of_packages })),
    };
    let must_be_whole = unsafe { process::take_told(WHOLE_BUILD) }.is_some() || fallback::is_careful();
    let whole = must_be_whole || refresh.is_some();
    fallback::allow(refresh.is_none());
    let everything = unsafe { process::take_told(EVERYTHING) };
    let (only_reached, everything) = (everything.as_ref().is_some_and(|x| x == "0"), everything.is_some_and(|x| x != "0"));
    let whole = whole || everything;
    if let (Some(place), true, false) = (&place, store.is_some(), whole)
        && let Some(restart) = process::restart_with(WHOLE_BUILD)
    {
        match timings.phase("load", || place.load(restart)) {
            Loading::Nothing => {}
            Loading::Broken => return Err(process::start_over(WHOLE_BUILD)),
            Loading::State(state) => {
                std::mem::forget(library);
                if state.is_from_elsewhere && !timings.phase("move", || rebuild::move_here(&project, &texts, state)) {
                    return Err(process::start_over(WHOLE_BUILD));
                }
                ledgers.extend(proofs::Trailed::new(o, &project, &state.loaded.sources).files);
                let read = stamps_of(&ledgers);
                let mut stamps = vec![];
                let job = rebuild::Job { o, project: &project, files: &files, texts: &texts, ledger: ledger_kept, store: store.as_ref(), output: &output };
                let Some(built) = rebuild::rebuild(&job, &mut *state, timings, &mut stamps)? else { return Err(process::start_over(WHOLE_BUILD)) };
                tell_of_the_rest(o, &state.loaded.sources);
                stamps.extend(state.loaded.sources.packages.stamps());
                stamps.extend(foreign::stamps(o, &state.loaded.asts[state.first_file..]));
                if matches!(built, Built::Apart) {
                    return Ok(built);
                }
                let succeeded = !matches!(built, Built::Nothing);
                let is_far = state.is_far(began, succeeded);
                let built = match (built, &programs) {
                    (Built::Printed, Some(programs)) => programs.build(state.checked.program_mut(), &state.loaded, state.first_file, timings)?,
                    (built, _) => built,
                };
                let built = finish(o, built, store.take().unwrap(), &keys, program_keys, stamps, &ledgers, read, began, &state.loaded.sources)?;
                if (is_far || always) && let Some(next) = place.reserve_next() {
                    process::start_beside(REFRESH, if succeeded { SUCCESS } else { "" }, next);
                } else {
                    place.note_what_was_missed(&state.edited);
                }
                state.keep_for_the_debugger(o, &output);
                return Ok(built);
            }
        }
    }
    if let (Some(place), false, true) = (&place, must_be_whole || everything, store.is_some()) {
        match timings.phase("load", || place.load_another_mode(|| process::restart_with(WHOLE_BUILD))) {
            Loading::Nothing => {}
            Loading::Broken => return Err(process::start_over(WHOLE_BUILD)),
            Loading::State(state) => {
                std::mem::forget(library);
                ledgers.extend(proofs::Trailed::new(o, &project, &state.loaded.sources).files);
                let read = stamps_of(&ledgers);
                let mut stamps = vec![];
                let job = rebuild::Job { o, project: &project, files: &files, texts: &texts, ledger: ledger_kept, store: store.as_ref(), output: &output };
                let Some(built) = rebuild::in_another_mode(&job, state, timings, &mut stamps)? else { return Err(process::start_over(WHOLE_BUILD)) };
                tell_of_the_rest(o, &state.loaded.sources);
                stamps.extend(state.loaded.sources.packages.stamps());
                stamps.extend(foreign::stamps(o, &state.loaded.asts[state.first_file..]));
                let has_failed = matches!(built, Built::Nothing);
                let built = if refresh.is_some() { built } else { finish(o, built, store.take().unwrap(), &keys, program_keys, stamps, &ledgers, read, began, &state.loaded.sources)? };
                if diagnostics::found_internal_error() || has_failed && refresh.as_ref().is_some_and(|wanted| wanted == SUCCESS) {
                    return Ok(built);
                }
                let try_out = |state: &mut State, what| rebuild::try_out(&rebuild::Job { o, project: &project, files: &files, texts: &texts, ledger: None, store: None, output: Path::new(process::NOWHERE) }, state, what);
                if refresh.is_some() {
                    if let Some(next) = next {
                        place.save_next(next, state, try_out);
                    }
                    dream_base::system::leave(0);
                }
                timings.phase("keep", || place.save_in_its_place(state, o.command != Command::Build, try_out));
                state.keep_for_the_debugger(o, &output);
                return Ok(built);
            }
        }
    }
    image::begin();
    let given = o;
    let names = ManuallyDrop::new(library.names);
    let access = if refresh.is_some() { Access::Look } else { o.access() };
    let mut loader = project.loader(library.loaded, access, &texts)?;
    loader.whole_packages = o.of_packages;
    let may_leave_out = !everything && project.merged().is_none() && builds_only_what_is_reached(o, &files, &output);
    loader.partly = if !may_leave_out { Partly::Never } else if only_reached { Partly::Always } else { Partly::WhereItPays };
    let main = loader.loaded.asts.len();
    loader.loaded.stamps.extend(files.iter().filter(|f| f.0 != project.file).map(|f| Stamp::of(&f.0)));
    timings.phase("parse", || loader.load(&files, &[]))?;
    let mut loaded = ManuallyDrop::new(loader.loaded);
    timings.measured(|| loaded.sources.files[main..].iter().map(|f| f.text.lines().count()).sum(), "lines");
    loaded.sources.is_released = o.engine == Engine::Optimizing;
    loaded.stamps.push(root.clone());
    loaded.stamps.extend(stamps_of_given);
    loaded.stamps = fewest(std::mem::take(&mut loaded.stamps));
    if let (Some(ast), Some(file)) = (loaded.asts.get(main), loaded.sources.files.get(main)) {
        if o.emit.contains(&Emit::Tokens) {
            print!("{}", dream_parse::dump::tokens(ast, file.base));
        }
        if o.emit.contains(&Emit::Ast) {
            print!("{}", dream_parse::dump::tree(ast, file.base));
        }
    }
    let mut found = Found { parsed: std::mem::take(&mut loaded.diags), ..Found::default() };
    let Loaded { asts, sources, .. } = &mut *loaded;
    let options = dream_expand::Options { record: o.command == Command::Expand, ..Default::default() };
    let mut expanded = timings.phase("expand", || dream_expand::expand_with(asts, sources, &names, options));
    timings.work(expanded.count, "macros");
    if o.command == Command::Expand {
        print_expansions(o, &expanded.expansions, &asts[main], sources);
    }
    found.expanded = std::mem::take(&mut expanded.diags);
    if project.merged().is_some() {
        found.parsed.extend(space::know_imports(&mut loaded, main));
    }
    if project.merged().is_some_and(|m| m.note_tests_apart(o, &loaded, main)) {
        return Ok(Built::Apart);
    }
    let Loaded { asts, sources, .. } = &*loaded;
    let mut judge = Judge { asts: &asts[main..], sources, real: None, first: library.checked.program().defs.len(), damage: Damage::default() };
    judge.text(&found);
    if o.command == Command::Expand {
        return Ok(if judge.damage.is_empty() { Built::Printed } else { Built::Nothing });
    }
    let o = &foreign::formed(o, &asts[main..], sources)?;
    let place = place.filter(|_| o.target.form != Form::Library && !everything);
    let proofs = proofs::Trailed::new(o, &project, sources);
    let proofs_files = proofs.files.clone();
    ledgers.extend(proofs_files.iter().cloned());
    let read = stamps_of(&ledgers);
    let mut results = None;
    let of_packages = || sources.files[main..].iter().take_while(|f| sources.packages.number_of(&f.module).is_some()).count();
    let whole = Whole { o, first_file: main, tested: if o.of_packages { of_packages() } else { files.len() }, loaded: &loaded, store: store.as_ref(), output: &output, keep: place.is_some() || builds_programs, shows_at_once: true, project: Some(&project), trails: Some(&proofs.trails) };
    let mut built = whole.build(ledger_kept, library.checked, judge, timings, found, &mut results, &Listener::default());
    let kept = if refresh.is_some() {
        Some(proofs.as_kept(o, &built))
    } else {
        proofs.keep(o, &built)?;
        None
    };
    tell_of_the_rest(o, sources);
    if matches!(built, Ok(Built::Apart)) {
        return built;
    }
    if let (Ok(Built::Printed), Some(programs), Some(results), None) = (&built, &programs, &mut results, &refresh) {
        built = programs.build(results.checked.program_mut(), &loaded, main, timings);
    }
    let Some(store) = store else {
        if let (Ok(Built::Program(_)), Some(results)) = (&built, results) {
            keep_for_the_debugger(o, &output, loaded, results);
        }
        return built;
    };
    if refresh.as_ref().is_some_and(|wanted| wanted == SUCCESS && matches!(built, Err(_) | Ok(Built::Nothing))) {
        return built;
    }
    let (built, store) = if refresh.is_some() { (built, None) } else { (built, Some(store)) };
    let stamps = loaded.stamps.iter().cloned().chain(loaded.sources.packages.stamps()).chain(foreign::stamps(o, &loaded.asts[main..])).collect();
    let built = match store {
        Some(store) => finish(o, built?, store, &keys, program_keys, stamps, &ledgers, read, began, &loaded.sources)?,
        None => built?,
    };
    let Some(results) = results.filter(|_| !diagnostics::found_internal_error()) else { return Ok(built) };
    if let Some(place) = place {
        let state = State::of(Made { loaded, names, first_file: main, expanded, results, began, roots: files.clone(), given: vec![], trails: kept.unwrap_or_else(|| proofs::as_they_are(&proofs_files)), read: None });
        let try_out = |state: &mut State, what| rebuild::try_out(&rebuild::Job { o: given, project: &project, files: &files, texts: &texts, ledger: None, store: None, output: Path::new(process::NOWHERE) }, state, what);
        if refresh.is_some() {
            if let Some(next) = next {
                place.save_next(next, Box::leak(Box::new(state)), try_out);
            }
            dream_base::system::leave(0);
        }
        let state = Box::leak(Box::new(state));
        timings.phase("keep", || place.save_in_its_place(state, o.command != Command::Build, try_out));
        state.keep_for_the_debugger(o, &output);
    } else if matches!(built, Built::Program(_)) {
        keep_for_the_debugger(o, &output, loaded, results);
    }
    Ok(built)
}

fn keep_for_the_debugger(o: &Options, output: &Path, loaded: ManuallyDrop<Loaded>, results: Results) {
    if !debugger::watches(o) {
        return std::mem::forget(results);
    }
    let Results { checked, lowered, .. } = results;
    debugger::first::keep(o, output, Box::leak(Box::new(checked)).program(), &Box::leak(Box::new(loaded)).sources, lowered);
}

pub fn tells_of_the_rest(o: &Options) -> bool {
    o.command != Command::Run || std::io::IsTerminal::is_terminal(&std::io::stderr())
}

fn tell_of_the_rest(o: &Options, sources: &SourceMap) {
    if tells_of_the_rest(o) {
        diagnostics::left_unchecked(sources.unread.not_checked);
    }
}

fn builds_only_what_is_reached(o: &Options, files: &[(PathBuf, String)], output: &Path) -> bool {
    let is_a_program = matches!(o.command, Command::Build | Command::Run) && !apk::is_app(o) && !foreign::is_library(o.target, output) && o.target.form == Form::Static && o.target.os != Os::Android;
    is_a_program && files.len() == 1 && o.emit.is_empty() && !o.coverage && !o.count_checks && !o.validate && !o.fuzz && !o.orders && !o.check_all
}

pub fn refresh_asked() -> (bool, Option<OsString>) {
    match std::env::var_os(REFRESH) {
        Some(when) if when == ALWAYS => (true, None),
        refresh => (false, refresh),
    }
}

pub fn now() -> Duration {
    SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).unwrap_or_default()
}

pub const WHOLE_BUILD: &str = "DREAM_WHOLE_BUILD";
pub fn must_see_everything(unread: &Unread, found: &Found) -> bool {
    let has_errors = |all: &[(DefId, dream_base::Diag)]| all.iter().any(|d| d.1.is_error());
    unread.is_missed() || unread.makes_more && (found.expanded.iter().any(|d| d.is_error()) || has_errors(&found.headers) || has_errors(&found.checked))
}

static LEAVES_SOME: AtomicBool = AtomicBool::new(false);
pub const EVERYTHING: &str = "DREAM_EVERYTHING";
pub const REFRESH: &str = "DREAM_REFRESH";
pub const SUCCESS: &str = "success";
const ALWAYS: &str = "always";

fn stamps_of(files: &[PathBuf]) -> Vec<Stamp> {
    files.iter().map(|f| Stamp::of(f)).collect()
}

#[allow(clippy::too_many_arguments)]
fn finish(o: &Options, built: Built, store: Store, keys: &[Hash128], [of_program, of_the_other]: [Option<Hash128>; 2], mut stamps: Vec<Stamp>, ledgers: &[PathBuf], ledgers_read: Vec<Stamp>, began: Duration, texts: &SourceMap) -> Result<Built, String> {
    if o.command != Command::Fix {
        diagnostics::release();
    }
    fallback::allow(false);
    let result = match &built {
        Built::Program(program) => Some(([program.clone()].into_iter().chain(generate::made_with(o, &program.path)).collect(), false)),
        Built::Library(files) => Some((files.clone(), false)),
        Built::Printed => Some((vec![], false)),
        Built::Programs(files) => Some((files.clone(), false)),
        Built::Nothing => Some((vec![], true)),
        Built::Counted(_) | Built::Apart => None,
    };
    let is_whole = o.command != Command::Fix || !diagnostics::is_holding();
    if let Some((mut written, failed)) = result.filter(|_| is_whole && !keys.is_empty() && !diagnostics::found_internal_error() && !fallback::had_a_mistake()) {
        for (kept, read) in stamps_of(ledgers).into_iter().zip(ledgers_read) {
            if kept == read { &mut stamps } else { &mut written }.push(kept);
        }
        let stamps = each_once(stamps);
        let of_check = LEAVES_SOME.load(Ordering::Relaxed) as usize;
        let records = if matches!(built, Built::Programs(_)) { &keys[of_check..] } else { &keys[of_check..keys.len().min(of_check + 1)] };
        let is_shared = matches!(built, Built::Program(_) | Built::Nothing);
        let shown = diagnostics::shown(failed);
        let left = if tells_of_the_rest(o) { NotChecked::default() } else { texts.unread.not_checked };
        let shown_to_the_other = diagnostics::shown_with(left, failed);
        let own = records.iter().copied().chain(of_program.filter(|_| is_shared)).map(|key| (key, &shown));
        let others = of_the_other.filter(|_| is_shared).map(|key| (key, &shown_to_the_other));
        fingerprint::record(&store, own.chain(others), began, &stamps, &written, texts);
    }
    let says_so = matches!(built, Built::Program(_) | Built::Library(_));
    keep(store, says_so);
    Ok(built)
}

pub fn keep(store: Store, says_so: bool) {
    let place = store.path().to_owned();
    if let Err(e) = store.commit()
        && says_so
    {
        diagnostics::remark(&format!("nothing is kept for the next build: cannot write {}: {e}", place.display()));
    }
}

fn print_expansions(o: &Options, expansions: &[dream_expand::Expansion], root: &dream_ast::Ast, sources: &SourceMap) {
    let line_of = |at: u32| sources.loc(at).map_or(0, |l| l.line);
    let here = |e: &&dream_expand::Expansion| e.file == root.file.0;
    let on = |e: &dream_expand::Expansion, line: u32| {
        let site = sources.called(e.site);
        (line_of(site.lo)..=line_of(site.hi)).contains(&line)
    };
    let around = |e: &dream_expand::Expansion, line: u32| {
        let items = root.items.iter().filter(|i| i.tokens.end as usize <= root.written).map(|i| &root.tokens[i.tokens.range()]).filter_map(|t| Some((t.first()?.lo, t.last()?.hi)));
        let smallest = items.filter(|(lo, hi)| (*lo..*hi).contains(&sources.called(e.site).lo)).min_by_key(|(lo, hi)| hi - lo);
        smallest.is_some_and(|(lo, hi)| (line_of(lo)..=line_of(hi)).contains(&line))
    };
    let shown: Vec<_> = match o.line {
        None => expansions.iter().filter(|e| sources.packages.member_of(&sources.file(e.file).module).is_none() && !sources.file(e.file).module.starts_with("std")).collect(),
        Some(line) if expansions.iter().filter(here).any(|e| on(e, line)) => expansions.iter().filter(here).filter(|e| on(e, line)).collect(),
        Some(line) => expansions.iter().filter(here).filter(|e| around(e, line)).collect(),
    };
    if let (Some(line), true) = (o.line, shown.is_empty()) {
        eprintln!("nothing is expanded on line {line} of {}", sources.file(root.file.0).path.display());
    }
    for e in shown {
        println!("{}:{}: {}\n{}\n", sources.file(e.file).path.display(), line_of(e.site.lo), e.name, e.text());
    }
}

#[derive(Clone, Copy)]
pub struct Recorded<'a> {
    pub project: &'a Project,
    pub is_kept: bool,
}

pub fn asks_what_it_trusts(o: &Options, sources: &SourceMap, program: &dream_thir::Program, d: DefId) -> bool {
    let packages = &sources.packages;
    packages.is_alone() || o.no_assume.is_some() || packages.member_of(&program.path(d)).is_none_or(|m| if m.is_ours { m.is_chosen } else { !m.is_vouched_for })
}

pub fn keep_ledger(ledger: Option<Recorded>, program: &dream_thir::Program, (asts, sources): (&[dream_ast::Sheet], &SourceMap), (assumptions, trusted): (&[dream_thir::Assumption], &[dream_thir::Assumption]), o: &Options, known: &mut Option<rights::Known>, changed: Option<&[DefId]>) -> Result<Vec<dream_base::Diag>, String> {
    let Some(Recorded { project, is_kept }) = ledger else { return Ok(vec![]) };
    let of_std = is_std(&project.modules_root);
    if of_std && !(o.check_proofs && o.engine == Engine::Optimizing) {
        return Ok(vec![]);
    }
    let packages = &sources.packages;
    let member = |d: DefId| packages.member_of(&program.path(d));
    let raw = if of_std { dream_prove::conditions_of_std(program).assumed } else { trusted.to_vec() };
    let all = [assumptions, &raw].concat();
    let is_whole = if of_std { o.inputs.iter().any(|i| i.located().is_dir()) } else { o.target.plain() == Target::host() };
    let groups = match project.merged() {
        Some(m) => m.ledgers(),
        None => [(project.modules_root.clone(), vec![])].into(),
    };
    let mut diags = vec![];
    let spellings = dream_base::package::Spellings::default();
    for (folder, globals) in groups {
        let is_own = |a: &&dream_thir::Assumption| match (packages.is_alone(), member(a.owner)) {
            (true, _) => true,
            (_, None) => globals.is_empty(),
            (_, Some(m)) => globals.contains(&m.global),
        };
        let own: Vec<dream_thir::Assumption> = all.iter().filter(is_own).copied().collect();
        let path = folder.join("dream.assume");
        let text = std::fs::read_to_string(path.located()).unwrap_or_default();
        if own.is_empty() && text.is_empty() {
            continue;
        }
        let mut ledger = Ledger { of_std, ..Ledger::parse(&text) };
        let is_known = |f: &dream_base::SourceFile| globals.is_empty() || packages.member_of(&f.module).is_some_and(|m| globals.contains(&m.global));
        let shown = |site: &str| packages.plain(site).into_owned();
        let found = ledger.update(program, &own, o.accept_assume, is_whole, &shown, |module, name| {
            let is_a_file = !of_std && spellings.has_file(&folder, &folder.join(module.replace('.', "/")).with_extension("dream"));
            let is_of_a_package = || sources.unread.is_a_part && !packages.is_alone();
            let read = || sources.files.iter().find(|f| packages.plain(&f.module) == module && is_known(f));
            let is_seen = |f: &dream_base::SourceFile| !sources.unread.is_a_part || !sources.unread.may_hold(&f.module, name);
            match is_a_file {
                true if read().is_some_and(is_seen) => Seen::Read,
                false if !is_of_a_package() => Seen::NoSuchModule,
                _ => Seen::NotRead,
            }
        });
        let new = ledger.render();
        if is_kept && found.is_empty() && new != text {
            if new.is_empty() {
                std::fs::remove_file(path.located()).or_else(|e| if e.kind() == std::io::ErrorKind::NotFound { Ok(()) } else { Err(format!("cannot write {}: {e}", path.display())) })?;
            } else {
                crate::format::write_whole(&path, &new)?;
            }
        }
        diags.extend(found);
    }
    if let Some(modules) = o.no_assume.as_ref().filter(|_| !of_std) {
        let refused = dream_prove::ledger::refused(program, &all, modules);
        diags.retain(|d| !modules.is_empty() && !refused.iter().any(|r| r.span == d.span));
        diags.extend(refused);
    }
    diags.extend(rights::unaccepted(program, sources, asts, &raw, o.of_packages, known, changed));
    Ok(diags)
}

pub struct Proofs<'s>(pub &'s Store);
impl dream_prove::ProofCache for Proofs<'_> {
    fn get(&self, key: Hash128) -> Option<Vec<u8>> {
        self.0.get(dream_store::key(Kind::Proof, key)).map(<[u8]>::to_vec)
    }
    fn put(&self, key: Hash128, proof: &[u8]) {
        self.0.put(dream_store::key(Kind::Proof, key), proof);
    }
}

pub struct Results {
    pub checked: ManuallyDrop<dream_sema::Known>,
    pub found: Found,
    pub left_out: Vec<DefId>,
    pub borrows: dream_borrow::Kept,
    pub proofs: dream_prove::Kept,
    pub lowered: Lowered,
}

#[derive(Default)]
pub struct Listener<'a> {
    pub uses: Option<&'a Uses>,
    pub before_proofs: Option<&'a dyn Fn(&dream_thir::Program, Vec<(DefId, dream_base::Span)>)>,
}

pub fn returning(o: &Options) -> dream_lower::Returning {
    use dream_lower::Returning::*;
    match std::env::var("DREAM_RETURNS").as_deref() {
        Ok("never") => Never,
        Ok("useful") => Useful,
        Ok("everywhere") => Everywhere,
        _ if o.check_facts => Everywhere,
        _ => Useful,
    }
}
pub fn closes_what_ended(o: &Options) -> bool {
    match std::env::var("DREAM_CLOSES").as_deref() {
        Ok("always" | "rests") => !o.orders,
        Ok("never") => false,
        _ => !o.orders && !o.fuzz && (o.engine == Engine::Interpreter || o.command == Command::Test && o.engine == Engine::Fast && o.target.os == Os::Linux),
    }
}
pub fn closes_every_page(o: &Options) -> bool {
    closes_what_ended(o) && std::env::var("DREAM_CLOSES").is_ok_and(|v| v == "always")
}
fn asks_ready(o: &Options) -> Option<Symbol> {
    let output = o.output.as_deref().filter(|_| o.target.form == Form::Library && !apk::is_app(o))?;
    Some(Symbol::intern(&header::question(output)))
}
pub fn lower_options(o: &Options, program: &dream_thir::Program) -> dream_lower::Opts {
    let target = if o.engine == Engine::Interpreter && !o.target.is_narrow() { Target::X64_LINUX } else { o.target };
    let trusts = program.trusts() || o.command == Command::Test && o.inputs.iter().any(|f| f.parent().is_some_and(is_std));
    dream_lower::Opts { target, small: o.small, tests: o.command == Command::Test, check_facts: o.check_facts, returning: returning(o), laws: o.engine == Engine::Optimizing, shared_blocks: o.engine == Engine::Optimizing && !target.is_wasm(), contracts: o.engine == Engine::Optimizing, homes: debugger::watches(o), choices: o.engine == Engine::Fast && !debugger::watches(o), watched: (o.engine != Engine::Optimizing || o.fuzz) && trusts, watches_all: program.trusts(), tells_leaks: if matches!(o.command, Command::Build | Command::Run) { dream_lower::Told::WhatStays } else { dream_lower::Told::Nothing }, leaks: o.command == Command::Test && o.engine != Engine::Optimizing && !o.orders, covered: o.fuzz, ordered: o.orders, widens_words: o.engine == Engine::Optimizing && o.target.is_narrow(), inline: o.engine != Engine::Interpreter, exports_of_std: o.exports_of_std, before_avx: generate::is_before_avx(o) && o.engine != Engine::Interpreter, for_debug: o.engine == Engine::Fast, closes_what_ended: closes_what_ended(o), closes_every_page: closes_every_page(o), interpreted: o.engine == Engine::Interpreter, hands_out_code: o.engine == Engine::Optimizing, asks_ready: asks_ready(o), ..Default::default() }
}

pub struct Whole<'a> {
    pub o: &'a Options,
    pub first_file: usize,
    pub tested: usize,
    pub loaded: &'a Loaded,
    pub store: Option<&'a Store>,
    pub output: &'a Path,
    pub keep: bool,
    pub shows_at_once: bool,
    pub project: Option<&'a Project>,
    pub trails: Option<&'a Trails>,
}

impl Whole<'_> {
    #[allow(clippy::too_many_arguments)]
    pub fn build(&self, ledger: Option<Recorded>, library: dream_sema::Known, judge: Judge, timings: &mut Timings, mut found: Found, results: &mut Option<Results>, listener: &Listener) -> Result<Built, String> {
        let Whole { o, first_file, tested, loaded, keep, .. } = *self;
        let sources = &loaded.sources;
        let first = judge.first;
        let looks_at_files = matches!(o.command, Command::Test | Command::Check | Command::Fix);
        let options = dream_sema::Options { check_all: o.check_all, first_tested: first_file, tested_files: if looks_at_files { tested } else { 0 }, all_of_tested: o.command != Command::Test, for_wasm: o.target.is_wasm(), lacks: if o.command == Command::Test { &[] } else { o.target.lacks() }, system: if o.command == Command::Test { "" } else { o.target.os.name() }, ..Default::default() };
        let (checked, noted) = timings.phase("check", || dream_sema::check_noting(library, &loaded.asts, sources, options, listener.uses));
        (found.headers, found.checked) = (noted.headers, noted.bodies);
        if must_see_everything(&sources.unread, &found) {
            return Err(process::start_over(EVERYTHING));
        }
        if let Some(project) = self.project {
            if project.merged().is_some_and(|m| m.note_apart(o, &found.headers)) {
                std::mem::forget(checked);
                return Ok(Built::Apart);
            }
            if space::look_again(o, project, &checked, loaded, loaded.asts.len() - judge.asts.len()) {
                std::mem::forget(checked);
                return Ok(Built::Apart);
            }
        }
        let mut checked = ManuallyDrop::new(checked);
        let program = checked.program_mut();
        program.std_is_built_in = loaded.std_is_built_in;
        if keep || self.store.is_some() {
            program.changeable.first = DefId(first as u32);
        }
        let bodies = program.bodies.iter().skip(first).flatten().count();
        timings.work(bodies, "bodies");
        if o.emit.contains(&Emit::Thir) {
            print!("{}", dream_sema::print::user_program(program, sources));
        }
        let users: Vec<DefId> = program.defs.ids().skip(first).collect();
        let mut borrows = dream_borrow::Kept::default();
        let moves = std::cell::Cell::new(vec![]);
        let borrow = |program: &dream_thir::Program, t: &mut Timings| {
            let found = t.phase("borrow", || dream_borrow::check_tracked(program, &users));
            t.work(bodies, "bodies");
            borrows = found.kept;
            moves.set(found.moves);
            (found.diags, found.noticed)
        };
        let tell = |program: &dream_thir::Program| listener.before_proofs.iter().for_each(|tell| tell(program, moves.take()));
        let (built, proofs, lowered, left_out) = self.judged(ledger, program, judge, timings, &mut found, borrow, tell)?;
        if keep || matches!(lowered, Lowered::Program(_)) {
            *results = Some(Results { checked, found, left_out, borrows, proofs, lowered });
        }
        Ok(built)
    }

    #[allow(clippy::too_many_arguments, clippy::type_complexity)]
    pub fn judged(&self, ledger: Option<Recorded>, program: &mut dream_thir::Program, mut judge: Judge, timings: &mut Timings, found: &mut Found, borrow: impl FnOnce(&dream_thir::Program, &mut Timings) -> (front::Owned, dream_borrow::Answers), tell: impl FnOnce(&dream_thir::Program)) -> Result<(Built, dream_prove::Kept, Lowered, Vec<DefId>), String> {
        let Whole { o, loaded, store, .. } = *self;
        let (sources, first) = (&loaded.sources, judge.first);
        let (mut proofs, mut noticed, mut trusted) = (dream_prove::Kept::default(), dream_borrow::Answers::default(), vec![]);
        let timings = std::cell::RefCell::new(timings);
        let judged = judge.bodies(
            program,
            found,
            None,
            |program, _| {
                let diags;
                (diags, noticed) = borrow(program, &mut timings.borrow_mut());
                diags
            },
            |program, _, found| {
                tell(program);
                let mut t = timings.borrow_mut();
                let cache = store.map(Proofs);
                let proven = t.phase("prove", || dream_prove::prove_and_keep(program, prove_options(o, loaded, first), &|p, d| asks_what_it_trusts(o, sources, p, d), cache.as_ref().map(|c| c as _), self.trails));
                t.work(proven.stats.checks as usize, "checks");
                if o.emit.contains(&Emit::Checks) {
                    println!("solver    {:>6} questions {:>4} given up {:>6} work", proven.stats.solver_calls, proven.stats.gave_up, proven.stats.work);
                }
                (found.proven, found.assumptions, proofs, trusted) = (proven.diags, proven.assumptions, proven.kept, proven.trusted);
                Some(())
            },
        );
        let Judged { failed, left_out } = judged.expect("everything was done");
        let timings = timings.into_inner();
        let (built, lowered) = if failed || diagnostics::hold(keep_ledger(ledger, program, (&loaded.asts, sources), (&found.assumptions, &trusted), o, &mut found.rights, None)?, sources) { (Built::Nothing, Lowered::Nothing) } else { self.lower(program, noticed, sources, first, timings)? };
        Ok((built, proofs, lowered, left_out))
    }

    fn show(&self) {
        if self.shows_at_once { _ = diagnostics::release() } else { diagnostics::separate() }
    }

    pub fn lower(&self, program: &dream_thir::Program, noticed: dream_borrow::Answers, sources: &SourceMap, first: usize, timings: &mut Timings) -> Result<(Built, Lowered), String> {
        let Whole { o, store, output, keep, .. } = *self;
        if o.command != Command::Fix {
            self.show();
        }
        if o.emit.contains(&Emit::Checks) {
            print!("{}", checks::unproven(program, sources, o.check_all));
        }
        let settled = |diags: Vec<Diag>| -> Vec<Diag> { diags.into_iter().map(|d| d.settled(sources)).collect() };
        let real = sources.as_written();
        if matches!(o.command, Command::Check | Command::Fix) {
            let told = if o.leaks { dream_lower::Told::WhatMayStay } else { dream_lower::Told::WhatStays };
            let dream_lower::Looked { diags, kept, leaves_some } = timings.phase("lower", || dream_lower::check_and_keep(program, noticed, sources, o.target, told, o.builds_each));
            LEAVES_SOME.store(o.builds_each && leaves_some, Ordering::Relaxed);
            let built = if diagnostics::hold(settled(diags), &real) { Built::Nothing } else { Built::Printed };
            return Ok((built, kept.map_or(Lowered::Nothing, Lowered::Checked)));
        }
        let coverage = o.coverage.then(|| Coverage::of(program));
        let noticed_again = o.small.then(|| noticed.clone());
        let (mut module, mut lowered, diags) = timings.phase("lower", || dream_lower::lower_and_keep(program, &generate::WithShaders::of(program, store), noticed, sources, dream_lower::Opts { points: coverage.as_ref().map(Coverage::points), ..lower_options(o, program) }));
        timings.measured(|| generate::instruction_count(&module), "insts");
        if diagnostics::hold(settled(diags), &real) {
            return Ok((Built::Nothing, Lowered::Nothing));
        }
        self.show();
        verify(|| dream_ir::verify::module(&module))?;
        let apart = if keep { Zone::Scratch } else { image::current() };
        if o.orders {
            timings.phase("orders", || crate::orders::insert(&mut module, sources))?;
            verify(|| dream_ir::verify::module(&module))?;
        }
        let words = if o.fuzz { crate::cover::words(&module) } else { vec![] };
        let is_plain = !o.fuzz && !o.orders && coverage.is_none();
        let again = |way: &Options, timings: &mut Timings| {
            let noticed = noticed_again.filter(|_| is_plain)?;
            let (module, lowered, diags) = timings.phase("lower", || dream_lower::lower_and_keep(program, &generate::WithShaders::of(program, store), noticed, sources, lower_options(way, program)));
            (!diags.iter().any(Diag::is_error)).then_some((module, lowered))
        };
        let chosen = generate::Smaller { o, sources, store, output }.way(&mut module, keep, again, timings)?.map(|(way, kept)| {
            lowered = kept;
            way
        });
        let optimized = keep.then(|| image::within(apart, || generate::optimize(chosen.as_ref().unwrap_or(o), &mut module, sources, store, timings, chosen.is_none()))).flatten();
        let keep = keep && chosen.is_none();
        let o = chosen.as_ref().unwrap_or(o);
        if o.fuzz {
            timings.phase("cover", || crate::cover::insert(&mut module, words, sources));
            verify(|| dream_ir::verify::module(&module))?;
        }
        if o.emit.contains(&Emit::Checks) && o.engine == Engine::Optimizing {
            print!("{}", checks::remaining(&module, sources));
        }
        if o.engine == Engine::Interpreter {
            let around = |at: Span| {
                let holds = |d: &DefId| program.body(*d).is_some_and(|b| b.value.0.is_some() && Some(b.exprs[b.value.0].span).is_some_and(|s| s.lo <= at.lo && at.lo < s.hi));
                let path = program.path(program.defs.ids().skip(first).find(holds)?);
                Some(path.split_once('.').map_or(path.clone(), |p| p.1.into()))
            };
            progress::before_running();
            let status = interpret::run(&module, sources, &o.program_args, o.command == Command::Test, &around)?;
            return Ok((Built::Counted(status), Lowered::Nothing));
        }
        if o.target.is_wasm() {
            if o.only_prints() {
                return Ok((Built::Printed, Lowered::Nothing));
            }
            if o.target.os == Os::Web {
                web::write_beside(program, &module, output, o.cpu, o.engine == Engine::Optimizing)?;
            }
            let made = generate::web_assembly(o, &module, sources, output, timings)?;
            return Ok((Built::Program(made), Lowered::Nothing));
        }
        if let Some(coverage) = coverage {
            let made = generate::executable(o, &module, sources, None, output, timings)?.0;
            if o.no_run {
                return Ok((Built::Printed, Lowered::Nothing));
            }
            progress::before_running();
            tell_tests(o, &Project::locate(o)?.directory);
            return Ok((Built::Counted(coverage.run(&made.path, &o.program_args, sources, o.diagnostics == Some(Style::Json))?), Lowered::Nothing));
        }
        if o.count_checks {
            let counters = checks::Counters::insert(&mut module, o.target);
            let made = generate::executable(o, &module, sources, None, output, timings)?.0;
            progress::before_running();
            return Ok((Built::Counted(counters.run(&made.path, &o.program_args, sources)?), Lowered::Nothing));
        }
        if o.only_prints() {
            if o.emit.contains(&Emit::Asm) {
                let shown = std::env::temp_dir().join(format!("dream-shown-{}", std::process::id()));
                let made = generate::executable(o, &module, sources, store, &shown, timings);
                _ = std::fs::remove_file(&shown);
                made?;
            }
            return Ok((Built::Printed, Lowered::Nothing));
        }
        let (made, code, pieces) = image::within(apart, || generate::executable(o, &module, sources, store, output, timings))?;
        if let (Some(lowered), true) = (&lowered, o.command == Command::Test && self.project.is_some_and(Project::is_of_all)) {
            timings.phase("tests", || tested::note(o, program, &lowered.tests(program), &module, &code, &made))?;
        }
        let lowered = match lowered {
            _ if apk::is_app(o) => return Ok((Built::Library(vec![made]), Lowered::Nothing)),
            _ if o.target.form == Form::Library => {
                let path = header::path(output);
                let text = header::write(program, sources, o.target, &path, &header::question(output));
                let header = own_program::write_beside(&path, text.as_bytes())?;
                let beside = foreign::written_beside(o, output)?;
                return Ok((Built::Library([made, header].into_iter().chain(beside).collect()), Lowered::Nothing));
            }
            Some(lowered) if keep || debugger::watches(o) => Lowered::Program(Box::new(Generated { module, code, pieces, lowered, optimized })),
            lowered => {
                std::mem::forget((module, code, pieces, lowered, optimized));
                Lowered::Nothing
            }
        };
        Ok((Built::Program(made), lowered))
    }
}

pub fn verify(check: impl FnOnce() -> Result<(), String>) -> Result<(), String> {
    if dream_opt::checks_itself()
        && let Err(e) = check()
    {
        return Err(format!("internal compiler error: {e}"));
    }
    Ok(())
}

pub fn prove_options(o: &Options, loaded: &Loaded, first: usize) -> dream_prove::Options {
    dream_prove::Options { check_proofs: o.check_proofs, optimize: o.engine != Engine::Fast || o.coverage, first, asks: false, std_when_asked: loaded.std_is_built_in && !o.check_all && !o.check_proofs && !o.coverage }
}
