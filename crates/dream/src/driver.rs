use crate::analysis::{module_name, program_around};
use crate::damage::Damage;
use crate::cli::{Cache, Command, Emit, Engine, Options};
use crate::library::Library;
use crate::modules::{Loaded, Loader, Stamp, package_of};
use crate::timing::Timings;
use crate::state::{Found, Loading, State};
use crate::{debugger, EXIT_FAILURE, EXIT_INTERNAL, api, bench, checks, diagnostics, fingerprint, fix, format, generate, highlight, interpret, lsp, process, query, rebuild, reduce, state};
use dream_base::image::{self, Zone};
use dream_base::{Diag, Hash128, SourceMap, Span};
use dream_obj::Target;
use dream_prove::ledger::Ledger;
use dream_store::{Kind, Store};
use dream_thir::DefId;
use std::mem::ManuallyDrop;
use std::path::{Component, Path, PathBuf};
use std::process::ExitCode;
use std::time::SystemTime;

pub struct Project {
    file: PathBuf,
    module: String,
    pub modules_root: PathBuf,
    directory: PathBuf,
    name: String,
    pub std: Option<PathBuf>,
}

fn is_std(directory: &Path) -> bool {
    ["prelude.dream", "traits.dream"].iter().all(|f| directory.join(f).is_file())
}

impl Project {
    pub fn locate(o: &Options) -> Result<Project, String> {
        let file = match &o.inputs[..] {
            [] if !Path::new("src/main.dream").is_file() && Path::new("main.dream").is_file() => PathBuf::from("main.dream"),
            [] => PathBuf::from("src/main.dream"),
            [one] if is_std(one) => one.join("prelude.dream"),
            [one] if one.is_dir() && !one.join("src/main.dream").is_file() && one.join("main.dream").is_file() => one.join("main.dream"),
            [one] if one.is_dir() => one.join("src/main.dream"),
            [one] => one.clone(),
            _ => return Err(format!("`dream {}` takes one root file", o.command.name())),
        };
        if !file.is_file() {
            return Err(format!("{} does not exist", file.display()));
        }
        let modules_root = file.parent().unwrap_or(Path::new("")).to_owned();
        let project = Project::around(&modules_root, &file)?;
        Ok(if project.std.is_some() { project } else { project.in_its_program() })
    }
    fn in_its_program(self) -> Project {
        let text = std::fs::read_to_string(&self.file).unwrap_or_default();
        let around = |file: &Path| {
            let modules_root = program_around(file, &text)?.parent()?.to_owned();
            let module = module_name(&modules_root, file);
            Some((modules_root, module))
        };
        let within = |p: &Path| p.components().all(|c| c != Component::ParentDir);
        let found = Some(&self.file).filter(|f| within(f)).and_then(|f| around(f)).or_else(|| around(&self.file.canonicalize().ok()?));
        match found {
            Some((modules_root, module)) => Project { directory: package_of(&modules_root).to_owned(), modules_root, module, ..self },
            None => self,
        }
    }
    pub fn around(modules_root: &Path, file: &Path) -> Result<Project, String> {
        let (file, modules_root) = (crate::modules::proven_by(file).unwrap_or_else(|| file.to_owned()), modules_root.to_owned());
        let module = file.file_stem().and_then(|s| s.to_str()).ok_or("the root file needs a name")?.to_owned();
        let std = Some(modules_root.clone()).filter(|d| is_std(d)).or_else(|| std::env::var_os("DREAM_STD").map(PathBuf::from));
        let directory = package_of(&modules_root).to_owned();
        let named = Path::new(".").join(&directory).canonicalize().ok().and_then(|d| Some(d.file_name()?.to_str()?.to_owned()));
        let name = if module == "main" { named.unwrap_or_else(|| module.clone()) } else { module.clone() };
        Ok(Project { file, module, modules_root, directory, name, std })
    }
    pub fn files(&self, o: &Options) -> Result<Vec<(PathBuf, String)>, String> {
        let Some(std) = self.std.as_ref().filter(|d| **d == self.modules_root) else { return Ok(vec![(self.file.clone(), self.module.clone())]) };
        let mut files = if o.inputs.iter().any(|i| i.is_dir()) {
            let entries = std::fs::read_dir(std).map_err(|e| format!("cannot read {}: {e}", std.display()))?;
            entries.flatten().map(|e| e.path()).filter(|p| p.extension().is_some_and(|e| e == "dream")).collect()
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
        match &o.cache {
            Cache::Project if self.std.is_some() => None,
            Cache::Project => Some(self.directory.join(".dream")),
            Cache::At(d) => Some(d.clone()),
            Cache::Off => None,
        }
    }
    fn output(&self, o: &Options) -> PathBuf {
        match (&o.output, self.cache_directory(o)) {
            (Some(out), _) => out.clone(),
            (None, Some(cache)) if o.command != Command::Build => cache.join(o.command.name()).join(&self.name),
            (None, None) if o.command != Command::Build => std::env::temp_dir().join(format!("dream-{}-{}", self.name, std::process::id())),
            (None, _) => PathBuf::from(&self.name),
        }
    }
}

pub fn run(o: &Options) -> Result<ExitCode, String> {
    match o.command {
        Command::Clean => clean(o),
        Command::Fmt => format::run(o),
        Command::Reduce => reduce::run(o),
        Command::Api => api::run(o),
        Command::Query => query::run(o),
        Command::Highlight => highlight::run(o),
        Command::Lsp => lsp::run(),
        _ => compile(o),
    }
}

fn clean(o: &Options) -> Result<ExitCode, String> {
    let directory = match &o.cache {
        Cache::At(d) => d.clone(),
        _ => o.inputs.first().cloned().unwrap_or_default().join(".dream"),
    };
    match std::fs::remove_dir_all(&directory) {
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => Err(format!("cannot delete {}: {e}", directory.display())),
        _ => Ok(ExitCode::SUCCESS),
    }
}

fn compile(o: &Options) -> Result<ExitCode, String> {
    let mut timings = Timings::start(o.time);
    let result = compile_timed(o, &mut timings);
    if o.command == Command::Fix {
        fix::apply()?;
    }
    diagnostics::release();
    if o.time {
        eprint!("{}", timings.table());
    }
    diagnostics::summarize();
    match (result?, o.command) {
        (Built::Program(program), Command::Bench) => bench::run(&program.path, &o.program_args),
        (Built::Program(program), Command::Run | Command::Test) if !o.no_run => debugger::run(o, &program.path),
        (Built::Counted(status), _) => Ok(status),
        (Built::Nothing, _) => Ok(ExitCode::from(if diagnostics::found_internal_error() { EXIT_INTERNAL } else { EXIT_FAILURE })),
        _ => Ok(ExitCode::SUCCESS),
    }
}

pub enum Built {
    Program(Stamp),
    Printed,
    Counted(ExitCode),
    Nothing,
}

fn compile_timed(o: &Options, timings: &mut Timings) -> Result<Built, String> {
    if !matches!(o.command, Command::Check | Command::Expand | Command::Fix) {
        generate::check_target(o)?;
    }
    let project = Project::locate(o)?;
    let output = project.output(o);
    let mut store = project.cache_directory(o).zip(dream_store::compiler_identity()).map(|(d, id)| Store::open(d.join("store"), id));
    let build_key = if o.emit.is_empty() && o.engine != Engine::Interpreter && !o.count_checks && !o.validate && !matches!(o.command, Command::Check | Command::Expand | Command::Fix) { fingerprint::build_key(o, &project.file, &output) } else { None };
    if let (Some(store), Some(key)) = (&store, build_key)
        && let Some(shown) = fingerprint::current(store, key)
    {
        diagnostics::show_again(&shown);
        return Ok(Built::Program(Stamp::of(&output)));
    }

    let root = Stamp::of(&project.file);
    let files = project.files(o)?;
    let library = if project.reads_std(o) { Library::default() } else { timings.phase("std", Library::std)? };
    let place = library.made.zip(build_key).zip(project.cache_directory(o)).filter(|_| o.engine == Engine::Fast || generate::opt_options(o).are_plain()).and_then(|((made, key), directory)| state::Place::new(&directory, key, made));
    let ledger = project.modules_root.join("dream.assume");
    let whole = unsafe {
        let asked = std::env::var_os(WHOLE_BUILD).is_some();
        std::env::remove_var(WHOLE_BUILD);
        asked
    };
    if let (Some(place), true, false) = (&place, store.is_some(), whole) {
        match timings.phase("load", || place.load()) {
            Loading::Nothing => {}
            Loading::Broken => return Err(process::start_over(WHOLE_BUILD)),
            Loading::State(state) => {
                std::mem::forget(library);
                let read = Stamp::of(&ledger);
                let mut stamps = vec![];
                let Some(built) = rebuild::rebuild(o, &mut *state, &ledger, store.as_ref().unwrap(), &output, timings, &mut stamps)? else { return Err(process::start_over(WHOLE_BUILD)) };
                stamps.extend(state.loaded.sources.package.stamps());
                return finish(built, store.take().unwrap(), build_key, stamps, &ledger, read);
            }
        }
    }
    let began = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).unwrap_or_default();
    image::begin();
    let names = ManuallyDrop::new(library.names);
    let mut loader = Loader::new(&project.modules_root, project.std.clone(), library.loaded);
    let main = loader.loaded.asts.len();
    timings.phase("parse", || loader.load(&files, &[]))?;
    let mut loaded = ManuallyDrop::new(loader.loaded);
    timings.measured(|| loaded.sources.files[main..].iter().map(|f| f.text.lines().count()).sum(), "lines");
    loaded.stamps.push(root.clone());
    if let (Some(ast), Some(file)) = (loaded.asts.get(main), loaded.sources.files.get(main)) {
        if o.emit.contains(&Emit::Tokens) {
            print!("{}", dream_parse::dump::tokens(ast, file.base));
        }
        if o.emit.contains(&Emit::Ast) {
            print!("{}", dream_parse::dump::tree(ast, file.base));
        }
    }
    let mut found = Found { parsed: std::mem::take(&mut loaded.diags), ..Found::default() };
    let mut damage = Damage::default();
    if diagnostics::hold(found.parsed.clone(), &loaded.sources) {
        damage.add(&found.parsed, &loaded.asts[main..], &loaded.sources);
    }
    let written_tokens: Vec<usize> = loaded.asts[main..].iter().map(|a| a.tokens.len()).collect();
    let Loaded { asts, sources, .. } = &mut *loaded;
    let options = dream_expand::Options { record: o.command == Command::Expand, ..Default::default() };
    let expanded = timings.phase("expand", || dream_expand::expand_with(asts, sources, &names, options));
    timings.work(expanded.count, "macros");
    if o.command == Command::Expand {
        print_expansions(o, &expanded.expansions, &asts[main], written_tokens[0], sources);
    }
    found.expanded = expanded.diags;
    let news = found.expanded.iter().filter(|d| !damage.caused(d)).cloned().collect();
    if diagnostics::hold(news, sources) {
        damage.add(&found.expanded, &asts[main..], sources);
    }
    if o.command == Command::Expand && !damage.is_empty() {
        return Ok(Built::Nothing);
    }
    if o.command == Command::Expand {
        return Ok(Built::Printed);
    }
    let read = Stamp::of(&ledger);
    let mut results = None;
    let built = build_program(o, &ledger, files.len(), library.checked, &loaded, main, store.as_ref(), &output, timings, found, damage, place.is_some(), &mut results);
    let Some(store) = store else { return built };
    let stamps = loaded.stamps.iter().cloned().chain(loaded.sources.package.stamps()).collect();
    let built = finish(built?, store, build_key, stamps, &ledger, read)?;
    if let (Built::Program(_), Some(r), Some(place)) = (&built, results, place) {
        let Results { checked, module, code, pieces, found, borrows, proofs, lowered, optimized } = r;
        let mut looked_into = expanded.looked_into;
        looked_into.extend_from_slice(checked.looked_into());
        loaded.sources.package.forget_contents();
        let state = State { loaded, checked, module, code, pieces, first_file: main, written_tokens, looked_into, outlines: vec![], found, borrows, proofs, lowered, optimized, began };
        timings.phase("keep", || place.save(state, o.command != Command::Build));
    }
    Ok(built)
}

const WHOLE_BUILD: &str = "DREAM_WHOLE_BUILD";

fn finish(built: Built, store: Store, key: Option<Hash128>, mut stamps: Vec<Stamp>, ledger: &Path, ledger_read: Stamp) -> Result<Built, String> {
    if let (Built::Program(program), Some(key)) = (&built, key) {
        let mut written = vec![program.clone()];
        let kept = Stamp::of(ledger);
        if kept == ledger_read { &mut stamps } else { &mut written }.push(kept);
        fingerprint::record(&store, key, &diagnostics::shown(), &stamps, &written);
    }
    let committed = store.commit().map_err(|e| format!("cannot write the definition store: {e}"));
    if matches!(built, Built::Program(_)) {
        committed?;
    }
    Ok(built)
}

fn print_expansions(o: &Options, expansions: &[dream_expand::Expansion], root: &dream_ast::Ast, written_tokens: usize, sources: &SourceMap) {
    let line_of = |at: u32| sources.loc(at).map_or(0, |l| l.line);
    let here = |e: &&dream_expand::Expansion| e.file == root.file.0;
    let on = |e: &dream_expand::Expansion, line: u32| {
        let site = sources.called(e.site);
        (line_of(site.lo)..=line_of(site.hi)).contains(&line)
    };
    let around = |e: &dream_expand::Expansion, line: u32| {
        let items = root.items.iter().filter(|i| i.tokens.end as usize <= written_tokens).map(|i| &root.tokens[i.tokens.range()]).filter_map(|t| Some((t.first()?.lo, t.last()?.hi)));
        let smallest = items.filter(|(lo, hi)| (*lo..*hi).contains(&sources.called(e.site).lo)).min_by_key(|(lo, hi)| hi - lo);
        smallest.is_some_and(|(lo, hi)| (line_of(lo)..=line_of(hi)).contains(&line))
    };
    let shown: Vec<_> = match o.line {
        None => expansions.iter().filter(|e| !sources.file(e.file).module.starts_with("std")).collect(),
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

pub fn keep_ledger(path: &Path, program: &dream_thir::Program, assumptions: &[dream_thir::Assumption], o: &Options) -> Result<Vec<dream_base::Diag>, String> {
    let of_std = path.parent().is_some_and(is_std);
    if of_std && !(o.check_proofs && o.engine == Engine::Optimizing) {
        return Ok(vec![]);
    }
    let text = std::fs::read_to_string(path).unwrap_or_default();
    let mut ledger = Ledger { of_std, ..Ledger::parse(&text) };
    let raw = if of_std { dream_prove::conditions(program, |_| true).assumed } else { vec![] };
    let diags = ledger.update(program, &[assumptions, &raw].concat(), o.accept_assume);
    let new = ledger.render();
    if diags.is_empty() && new != text {
        let written = if new.is_empty() { std::fs::remove_file(path) } else { std::fs::write(path, new) };
        written.map_err(|e| format!("cannot write {}: {e}", path.display()))?;
    }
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

struct Results {
    checked: ManuallyDrop<dream_sema::Known>,
    module: dream_ir::Module,
    code: Vec<Option<dream_x64::obj::Code>>,
    pieces: dream_link::Pieces,
    found: Found,
    borrows: dream_borrow::Kept,
    proofs: dream_prove::Kept,
    lowered: dream_lower::Kept,
    optimized: Option<dream_opt::Kept>,
}

pub fn lower_options(o: &Options) -> dream_lower::Opts {
    let target = if o.engine == Engine::Interpreter { Target::X64_LINUX } else { o.target };
    dream_lower::Opts { target, tests: o.command == Command::Test, check_facts: o.check_facts, laws: o.engine == Engine::Optimizing, contracts: o.engine == Engine::Optimizing, homes: debugger::watches(o), choices: o.engine == Engine::Fast && !debugger::watches(o), ..Default::default() }
}

fn build_program(o: &Options, ledger: &Path, tested: usize, library: dream_sema::Known, loaded: &Loaded, main: usize, store: Option<&Store>, output: &Path, timings: &mut Timings, mut found: Found, mut damage: Damage, keep: bool, results: &mut Option<Results>) -> Result<Built, String> {
    let sources = &loaded.sources;
    let first = library.program().defs.len();
    let options = dream_sema::Options { check_all: o.check_all, tested_files: if matches!(o.command, Command::Test | Command::Check | Command::Fix) { tested } else { 0 }, ..Default::default() };
    let (checked, diags) = timings.phase("check", || dream_sema::check_by_owner(library, &loaded.asts, sources, options));
    found.checked = diags;
    let mut checked = ManuallyDrop::new(checked);
    let program = checked.program_mut();
    if keep {
        program.changeable.first = DefId(first as u32);
    }
    let bodies = program.bodies.iter().skip(first).flatten().count();
    timings.work(bodies, "bodies");
    if o.emit.contains(&Emit::Thir) {
        print!("{}", dream_sema::print::user_program(program, sources));
    }
    let asts = &loaded.asts[main..];
    let mut news = without_owners(&found.checked);
    news.retain(|d| !damage.caused(d));
    if diagnostics::hold(dream_sema::arrange(news, sources), sources) {
        damage.add(found.checked.iter().map(|f| &f.1), asts, sources);
    }
    let users: Vec<DefId> = program.defs.ids().skip(first).collect();
    if !damage.is_empty() {
        damage.leave_out(program, users.iter().copied());
    }
    let (diags, borrows) = timings.phase("borrow", || dream_borrow::check_tracked(program, &users));
    found.borrowed = diags;
    timings.work(bodies, "bodies");
    if diagnostics::hold(without_owners(&found.borrowed), sources) {
        damage.add(found.borrowed.iter().map(|f| &f.1), asts, sources);
    }
    if !damage.is_empty() {
        damage.leave_out(program, users.iter().copied());
    }
    let options = prove_options(o, first);
    let proofs = store.map(Proofs);
    let proven = timings.phase("prove", || dream_prove::prove_and_keep(program, options, proofs.as_ref().map(|c| c as _)));
    (found.proven, found.assumptions) = (proven.diags, proven.assumptions);
    damage.forget_caused(program, &mut found.proven);
    timings.work(proven.stats.checks as usize, "checks");
    let unproven = diagnostics::hold(without_owners(&found.proven), sources);
    if unproven || !damage.is_empty() || diagnostics::hold(keep_ledger(ledger, program, &found.assumptions, o)?, sources) {
        return Ok(Built::Nothing);
    }
    if o.command != Command::Fix {
        diagnostics::release();
    }
    if o.emit.contains(&Emit::Checks) {
        print!("{}", checks::unproven(program, sources, o.check_all));
    }
    if matches!(o.command, Command::Check | Command::Fix) {
        let diags = timings.phase("lower", || dream_lower::check(program, sources, o.target));
        return Ok(if diagnostics::hold(diags, sources) { Built::Nothing } else { Built::Printed });
    }
    let (mut module, lowered, diags) = timings.phase("lower", || dream_lower::lower_and_keep(program, &*program, sources, lower_options(o)));
    timings.measured(|| generate::instruction_count(&module), "insts");
    if diagnostics::report(&diags, sources) {
        return Ok(Built::Nothing);
    }
    verify(|| dream_ir::verify::module(&module))?;
    let optimized = image::within(Zone::Scratch, || generate::optimize(o, &mut module, timings, keep));
    if o.emit.contains(&Emit::Checks) && o.engine == Engine::Optimizing {
        print!("{}", checks::remaining(&module, sources));
    }
    if o.engine == Engine::Interpreter {
        let around = |at: Span| {
            let holds = |d: &DefId| program.body(*d).is_some_and(|b| b.value.0.is_some() && Some(b.exprs[b.value.0].span).is_some_and(|s| s.lo <= at.lo && at.lo < s.hi));
            let path = program.path(program.defs.ids().skip(first).find(holds)?);
            Some(path.split_once('.').map_or(path.clone(), |p| p.1.into()))
        };
        return interpret::run(&module, sources, &o.program_args, o.command == Command::Test, &around).map(Built::Counted);
    }
    if o.count_checks {
        let counters = checks::Counters::insert(&mut module);
        generate::executable(o, &module, sources, None, output, timings)?;
        return counters.run(output, &o.program_args, sources).map(Built::Counted);
    }
    let (program, code, pieces) = image::within(Zone::Scratch, || generate::executable(o, &module, sources, store, output, timings))?;
    if keep && diags.is_empty() && let Some(lowered) = lowered {
        *results = Some(Results { checked, module, code, pieces, found, borrows, proofs: proven.kept, lowered, optimized });
    } else {
        std::mem::forget((module, code, pieces, borrows, proven.kept, lowered, optimized));
    }
    Ok(Built::Program(program))
}

pub fn verify(check: impl FnOnce() -> Result<(), String>) -> Result<(), String> {
    if dream_opt::checks_itself()
        && let Err(e) = check()
    {
        return Err(format!("internal compiler error: {e}"));
    }
    Ok(())
}

pub fn prove_options(o: &Options, first: usize) -> dream_prove::Options {
    dream_prove::Options { check_proofs: o.check_proofs, optimize: o.engine != Engine::Fast, first }
}

pub fn without_owners(found: &[(DefId, Diag)]) -> Vec<Diag> {
    found.iter().map(|f| f.1.clone()).collect()
}
