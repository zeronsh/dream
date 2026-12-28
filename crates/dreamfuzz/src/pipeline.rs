use crate::behaviour::{Behaviour, End};
use crate::isolate::{self, Ending};
use crate::probes::{self, Probe};
use crate::{execute, interpret};
use dream::backend;
use dream::cli::Engine;
use dream::library::Library;
use dream::modules::{Loaded, Loader};
use dream_base::{Diag, FileId, SourceMap};
use dream_cpu::{Arch, Cpu, Features};
use dream_ir::Module;
use dream_link::{Pieces, Program};
use dream_lower::Returning;
use dream_obj::Target;
use dream_thir::DefId;
use std::mem::ManuallyDrop;
use std::path::Path;
use std::sync::LazyLock;

pub const FILE: &str = "case.dream";
const MODULE: &str = "case";
const MOST_VALIDATED: usize = 8000;
const MOST_SHOWN: usize = 100;

pub struct Rejected {
    pub phase: &'static str,
    pub diags: Vec<Diag>,
    pub sources: SourceMap,
}
impl Rejected {
    pub fn errors(&self) -> impl Iterator<Item = &Diag> {
        self.diags.iter().filter(|d| d.is_error())
    }
    pub fn render(&self) -> String {
        self.diags.iter().filter(|d| !d.is_error()).take(MOST_SHOWN).for_each(|d| _ = d.render(&self.sources, false));
        self.errors().take(MOST_SHOWN).map(|d| d.render(&self.sources, false)).collect::<Vec<_>>().join("\n")
    }
    pub fn json(&self) -> String {
        self.diags.iter().map(|d| d.json(&self.sources)).collect::<Vec<_>>().join("\n")
    }
}

pub struct Std(ManuallyDrop<Library>);
impl Std {
    pub fn load() -> Std {
        Std(ManuallyDrop::new(Library::std().expect("the standard library is fine")))
    }
    fn for_this_process(&self) -> Library {
        unsafe { std::ptr::read(&*self.0) }
    }
}

pub struct Checked {
    known: ManuallyDrop<dream_sema::Known>,
    loaded: ManuallyDrop<Loaded>,
    first: usize,
    probes: Vec<Probe>,
    moves_tasks: bool,
}

pub fn target() -> Target {
    static TARGET: LazyLock<Target> = LazyLock::new(|| {
        let Ok(name) = std::env::var("DREAM_FUZZ_TARGET") else { return Target::host() };
        Target::MACHINES.into_iter().find(|t| t.name() == name).unwrap_or_else(|| panic!("`{name}` is no target of this fuzzer"))
    });
    *TARGET
}

fn closes_what_ended() -> bool {
    static CLOSES: LazyLock<bool> = LazyLock::new(|| std::env::var("DREAM_CLOSES").is_ok_and(|v| v == "always"));
    *CLOSES
}

fn rejects(diags: &[Diag]) -> bool {
    diags.iter().any(Diag::is_error)
}

pub fn check(std: &Std, text: &str) -> Result<Checked, Rejected> {
    check_with(std, text, None)
}

pub fn check_with(std: &Std, text: &str, probes: Option<u64>) -> Result<Checked, Rejected> {
    let library = std.for_this_process();
    let names = ManuallyDrop::new(library.names);
    let first = library.checked.program().defs.len();
    let mut loader = Loader::new(Path::new("/nowhere"), None, library.loaded);
    loader.load_texts(vec![(FILE.into(), MODULE.into(), text.into())], &[]).unwrap_or_else(|e| panic!("the loader failed: {e}"));
    let mut loaded = ManuallyDrop::new(loader.loaded);
    let refused = |phase, diags, loaded: &mut Loaded| Err(Rejected { phase, diags, sources: std::mem::take(&mut loaded.sources) });
    let diags = std::mem::take(&mut loaded.diags);
    if rejects(&diags) {
        return refused("parse", diags, &mut loaded);
    }
    let Loaded { asts, sources, .. } = &mut *loaded;
    let diags = dream_expand::expand_with(asts, sources, &names, Default::default()).diags;
    if rejects(&diags) {
        return refused("expand", diags, &mut loaded);
    }
    let (known, diags) = dream_sema::check_after(library.checked, &loaded.asts, &loaded.sources, Default::default());
    let mut known = ManuallyDrop::new(known);
    if rejects(&diags) {
        return refused("check", diags, &mut loaded);
    }
    let program = known.program();
    let own: Vec<DefId> = program.defs.ids().skip(first).collect();
    let diags: Vec<Diag> = dream_borrow::check_tracked(program, &own).diags.into_iter().map(|d| d.1).collect();
    if rejects(&diags) {
        return refused("borrow", diags, &mut loaded);
    }
    let probes = probes.map_or(vec![], |seed| probes::put_into(known.program_mut(), &own, seed));
    Ok(Checked { known, loaded, first, probes, moves_tasks: text.contains("Cores") && target().can_move_tasks() })
}

impl Checked {
    fn target(&self) -> Target {
        Target { moves_tasks: self.moves_tasks, ..target() }
    }
    pub fn asked(&self) -> String {
        let p = self.known.program();
        let is_dead = |b: &dream_thir::Body, e: dream_thir::ExprId| b.facts.get(e.0 as usize).is_some_and(|f| f & dream_thir::fact::UNREACHABLE != 0);
        let mut answered = 0;
        for d in p.defs.ids().skip(self.first) {
            let Some(b) = p.body(d) else { continue };
            for e in b.exprs.iter() {
                if let dream_thir::ExprKind::If { then, els, .. } = e.kind {
                    answered += (self.probes.iter().any(|p| p.span == e.span) && (is_dead(b, then) || is_dead(b, els))) as usize;
                }
            }
        }
        format!("{answered} of {} questions answered", self.probes.len())
    }
    pub fn disproved(&self, stderr: &str) -> Vec<String> {
        let place = |at: u32| self.loaded.sources.loc(at).map_or(String::new(), |l| format!("{}:{}", l.line, l.col));
        let is_named = |p: &&Probe| stderr.lines().any(|l| l.ends_with(&format!(".dream:{}", place(p.span.lo))));
        let show = |p: &Probe| format!("line {}: {}", place(p.near), p.what);
        let named: Vec<String> = self.probes.iter().filter(is_named).map(show).collect();
        if named.is_empty() { self.probes.iter().filter(|p| p.is_promise).map(show).collect() } else { named }
    }
    fn refuse(&mut self, phase: &'static str, diags: Vec<Diag>) -> Rejected {
        Rejected { phase, diags, sources: std::mem::take(&mut self.loaded.sources) }
    }
    pub fn check_constants(&mut self) -> Result<(), Rejected> {
        let diags = dream_lower::check(self.known.program(), &self.loaded.sources, self.target());
        if rejects(&diags) { Err(self.refuse("constants", diags)) } else { Ok(()) }
    }
    pub fn prove(&mut self, optimize: bool) -> Result<(), Rejected> {
        let options = dream_prove::Options { optimize, first: self.first, asks: !self.probes.is_empty(), ..Default::default() };
        let (mut diags, mut assumptions, _) = dream_prove::prove_all(self.known.program_mut(), options, None);
        assumptions.extend(dream_prove::conditions_of_trusted(self.known.program()).assumed);
        diags.extend(dream_prove::ledger::Ledger::default().update(self.known.program(), &assumptions, false, true, &|m| m.to_owned(), |_, _| dream_prove::ledger::Seen::NoSuchModule));
        if rejects(&diags) { Err(self.refuse("prove", diags)) } else { Ok(()) }
    }
    pub fn lower(&mut self, check_facts: bool, choices: bool, small: bool) -> Result<Module, Rejected> {
        self.lower_for(self.target().baseline(), check_facts, choices, small)
    }
    pub fn lower_for(&mut self, cpu: &Cpu, check_facts: bool, choices: bool, small: bool) -> Result<Module, Rejected> {
        let relies = !choices;
        let returning = match (choices, check_facts) {
            (true, _) => Returning::Never,
            (_, true) => Returning::Everywhere,
            _ => Returning::Useful,
        };
        let options = dream_lower::Opts { target: self.target(), small, check_facts, choices, returning, laws: relies, contracts: relies, before_avx: is_before_avx(cpu), closes_what_ended: closes_what_ended(), closes_every_page: closes_what_ended(), interpreted: closes_what_ended(), hands_out_code: relies, ..Default::default() };
        let (module, diags) = dream_lower::lower(self.known.program(), &self.loaded.sources, options);
        if rejects(&diags) {
            return Err(self.refuse("lower", diags));
        }
        if let Err(e) = dream_ir::verify::module(&module) {
            panic!("lowering made invalid IR: {e}");
        }
        Ok(module)
    }
    pub fn run_native(&self, module: &Module, engine: Engine, Tuning { cpu, small }: Tuning, validate: bool, processor_time: u64) -> Behaviour {
        let code = backend::compile(module, self.target(), engine, dream_cpu::CpuName::of(cpu), small, None).expect("both backends generate code");
        let is_validated = validate && instructions(module) < MOST_VALIDATED;
        if is_validated {
            crate::isolate::take_time_to_validate();
            crate::isolate::mark(crate::isolate::MAY_BE_SLOW);
            if let Err(why) = backend::validate(module, self.target(), engine, cpu, &code) {
                panic!("the translation is wrong: {why}");
            }
            crate::isolate::mark(crate::isolate::PROGRAM);
        }
        let program = Program { target: self.target(), module, code: &code, cut: &[], sources: &self.loaded.sources, needs: Default::default() };
        let debug_info = engine == Engine::Fast;
        let pieces = Pieces::new(&program, debug_info);
        let options = dream_link::Options { compiled_for: &cpu.name, needs: dream_codegen::features_used(cpu.arch, cpu.features), symbols: true, debug_info, relax: engine == Engine::Optimizing, ..Default::default() };
        execute::run(&dream_link::link_pieces(&program, &pieces, options).expect("the program can be linked"), processor_time)
    }
}

pub fn is_before_avx(cpu: &Cpu) -> bool {
    cpu.arch == Arch::X64 && !cpu.has_avx()
}

fn instructions(module: &Module) -> usize {
    module.bodies.iter().flatten().map(|f| f.insts.len()).sum()
}

fn runs_an_empty_program(std: &Std, cpu: &'static Cpu) -> String {
    let ran = check(std, "fn main() {}").and_then(|mut checked| {
        let module = checked.lower(false, true, false)?;
        Ok(checked.run_native(&module, Engine::Fast, Tuning::fast(cpu), false, execute::PROCESSOR_TIME))
    });
    if ran.is_ok_and(|b| b.end == End::Exit(0)) { "runs".into() } else { String::new() }
}

pub fn processors(std: &Std) -> Vec<&'static Cpu> {
    if target().arch != Target::host().arch {
        return Cpu::all(target().arch).filter(|cpu| matches!(isolate::run(|| runs_an_empty_program(std, cpu)), Ending::Done(said) if said == "runs")).collect();
    }
    let here = Features::of_this_machine();
    Cpu::all(target().arch).filter(|c| dream_codegen::features_used(c.arch, c.features).minus(here).is_empty()).collect()
}

#[derive(Clone, Copy, PartialEq)]
pub struct Tuning {
    pub cpu: &'static Cpu,
    pub small: bool,
}
impl Tuning {
    pub fn fast(cpu: &'static Cpu) -> Tuning {
        Tuning { cpu, small: false }
    }
    pub fn name(self) -> String {
        format!("{}{}", self.cpu.name, if self.small { " small" } else { "" })
    }
}

pub fn optimized(module: &Module, Tuning { cpu, small }: Tuning) -> Module {
    let mut m = module.clone();
    let options = dream_opt::Opts { verify: false, cpu, small, ..Default::default() };
    dream_opt::optimize(&mut m, &options);
    if let Err(e) = dream_ir::verify::module(&m) {
        panic!("the optimizer made invalid IR: {e}");
    }
    m
}

pub fn run_interpreted(module: &Module, fuel: u64) -> Behaviour {
    interpret::run(module, fuel)
}

pub fn formatted(text: &str) -> Result<String, Diag> {
    let mut sources = SourceMap::default();
    let id: FileId = sources.add(FILE, MODULE, text);
    let done = dream_fmt::format(id, sources.file(id))?;
    done.problems.iter().take(MOST_SHOWN).for_each(|d| _ = d.render(&sources, false));
    Ok(done.text)
}
