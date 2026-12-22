use crate::behaviour::Behaviour;
use crate::{interpret, native};
use dream::backend;
use dream::cli::Engine;
use dream::modules::{Loaded, Loader};
use dream_base::{Diag, SourceMap};
use dream_ir::Module;
use dream_link::{CodeRef, Program as LinkInput};
use dream_store::Store;
use dream_thir::Program;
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
    let mut loader = Loader::new(Path::new("."), None, false);
    let refused = |phase, diags, loaded: &mut Loaded| Rejected { phase, diags, sources: std::mem::take(&mut loaded.sources) };
    let internal = |message: String| panic!("the loader failed: {message}");
    loader.load_texts(vec![(FILE.into(), MODULE.into(), text.into())], &[]).unwrap_or_else(internal);
    let mut first = 0;
    while first < loader.loaded.asts.len() {
        let diags = std::mem::take(&mut loader.loaded.diags);
        if rejects(&diags) {
            return Err(refused("parse", diags, &mut loader.loaded));
        }
        let expanded = loader.expand_from(&mut first, false).unwrap_or_else(|message| panic!("the loader failed: {message}"));
        if rejects(&expanded.diags) {
            return Err(refused("expand", expanded.diags, &mut loader.loaded));
        }
    }
    let loaded = &mut loader.loaded;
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
    pub fn lower(&mut self, optimize: bool) -> Result<Module, Rejected> {
        let (diags, _, _) = dream_prove::prove_all(&mut self.program, dream_prove::Options { check_proofs: false, optimize }, None);
        if rejects(&diags) {
            return Err(self.refuse("prove", diags));
        }
        let (module, diags) = dream_lower::lower(&self.program, &self.sources, Default::default());
        if rejects(&diags) {
            return Err(self.refuse("lower", diags));
        }
        if let Err(e) = dream_ir::verify::module(&module) {
            panic!("lowering made invalid IR: {e}");
        }
        Ok(module)
    }
}

pub fn optimized(module: &Module, skip: &[String]) -> Module {
    let mut m = module.clone();
    let options = dream_opt::Opts { verify: false, skip: skip.to_vec(), ..Default::default() };
    dream_opt::optimize(&mut m, &options);
    if let Err(e) = dream_ir::verify::module(&m) {
        panic!("the optimizer made invalid IR: {e}");
    }
    m
}

pub fn run_native(module: &Module, engine: Engine) -> Behaviour {
    let hosted = native::hosted(module);
    let code = backend::compile(&hosted, engine, None).expect("both backends generate code");
    native::run(&hosted, &code)
}

pub fn run_interpreted(module: &Module, fuel: u64) -> Behaviour {
    interpret::run(module, fuel)
}

pub fn executable(module: &Module, sources: &SourceMap, engine: Engine, store: Option<&Store>) -> Vec<u8> {
    let code = backend::compile(module, engine, store).expect("both backends generate code");
    let refs: Vec<_> = code.iter().map(|c| c.as_ref().map(CodeRef::from)).collect();
    let options = dream_link::Options { symbols: true, debug_info: engine == Engine::Fast };
    dream_link::link(&LinkInput { module, code: &refs, sources }, options).expect("a verified module links")
}
