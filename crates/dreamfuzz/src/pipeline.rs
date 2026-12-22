use dream_cpu::Cpu;
use crate::behaviour::Behaviour;
use crate::{interpret, native};
use dream::backend;
use dream::cli::Engine;
use dream::modules::{Loaded, Loader};
use dream_base::{Diag, SourceMap};
use dream_ir::Module;
use dream_thir::Program;
use dream_x64::obj::Target;
use std::path::Path;

pub const FILE: &str = "case.dream";
const MODULE: &str = "case";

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
        self.errors().map(|d| d.render(&self.sources, false)).collect::<Vec<_>>().join("\n")
    }
}

pub struct Checked {
    pub program: Program,
    pub sources: SourceMap,
}

fn rejects(diags: &[Diag]) -> bool {
    diags.iter().any(Diag::is_error)
}

pub fn check(text: &str) -> Result<Checked, Rejected> {
    let mut loader = Loader::new(Path::new("."), None, Loaded::default());
    let refused = |phase, diags, loaded: &mut Loaded| Rejected { phase, diags, sources: std::mem::take(&mut loaded.sources) };
    let internal = |message: String| panic!("the loader failed: {message}");
    loader.load_texts(vec![(FILE.into(), MODULE.into(), text.into())], &[]).unwrap_or_else(internal);
    let loaded = &mut loader.loaded;
    let diags = std::mem::take(&mut loaded.diags);
    if rejects(&diags) {
        return Err(refused("parse", diags, loaded));
    }
    let diags = dream_expand::expand(&mut loaded.asts, &loaded.sources);
    if rejects(&diags) {
        return Err(refused("expand", diags, loaded));
    }
    let (program, diags) = dream_sema::check(&loaded.asts, &loaded.sources, Default::default());
    if rejects(&diags) {
        return Err(refused("check", diags, loaded));
    }
    let diags = dream_borrow::check(&program);
    if rejects(&diags) {
        return Err(refused("borrow", diags, loaded));
    }
    Ok(Checked { program, sources: std::mem::take(&mut loaded.sources) })
}

impl Checked {
    fn refuse(&mut self, phase: &'static str, diags: Vec<Diag>) -> Rejected {
        Rejected { phase, diags, sources: std::mem::take(&mut self.sources) }
    }
    pub fn prove(&mut self, optimize: bool) -> Result<(), Rejected> {
        let (diags, _, _) = dream_prove::prove_all(&mut self.program, dream_prove::Options { optimize, ..Default::default() }, None);
        if rejects(&diags) {
            return Err(self.refuse("prove", diags));
        }
        Ok(())
    }
    pub fn lower(&mut self, check_facts: bool) -> Result<Module, Rejected> {
        let (module, diags) = dream_lower::lower(&self.program, &self.sources, dream_lower::Opts { check_facts, ..Default::default() });
        if rejects(&diags) {
            return Err(self.refuse("lower", diags));
        }
        if let Err(e) = dream_ir::verify::module(&module) {
            panic!("lowering made invalid IR: {e}");
        }
        Ok(module)
    }
}

fn target(module: &Module) -> &'static Cpu {
    let baseline = Cpu::baseline();
    if module.decls.len() % 2 == 0 { baseline } else { Cpu::native().unwrap_or(baseline) }
}

pub fn optimized(module: &Module) -> Module {
    let mut m = module.clone();
    let options = dream_opt::Opts { verify: false, cpu: target(module), ..Default::default() };
    dream_opt::optimize(&mut m, &options);
    if let Err(e) = dream_ir::verify::module(&m) {
        panic!("the optimizer made invalid IR: {e}");
    }
    m
}

pub fn run_native(module: &Module, engine: Engine) -> Behaviour {
    let hosted = native::hosted(module);
    let code = backend::compile(&hosted, Target::X64_LINUX, engine, target(module), None).expect("both backends generate code");
    native::run(&hosted, &code)
}

pub fn run_interpreted(module: &Module, fuel: u64) -> Behaviour {
    interpret::run(module, fuel)
}
