use crate::cli::{Cache, Emit, Engine, Options};
use crate::timing::Timings;
use crate::{backend, interpret, process};
use dream_base::SourceMap;
use dream_ir::Module;
use dream_link::{CodeRef, Program};
use dream_store::Store;
use std::path::PathBuf;
use std::process::ExitCode;

fn instruction_count(m: &Module) -> usize {
    m.bodies.iter().flatten().flat_map(|f| f.blocks.iter()).map(|b| b.insts.len() + 1).sum()
}

pub fn run(o: &Options) -> Result<ExitCode, String> {
    let [input] = &o.inputs[..] else { return Err("`dream ir` takes one file".into()) };
    let mut timings = Timings::start();
    let text = std::fs::read_to_string(input).map_err(|e| format!("cannot read {}: {e}", input.display()))?;
    let mut module = timings.phase("parse", || dream_ir::parse::parse_module(&text)).map_err(|e| format!("{}: {e}", input.display()))?;
    timings.work(text.len(), "bytes");
    timings.phase("verify", || dream_ir::verify::module(&module)).map_err(|e| format!("{}: {e}", input.display()))?;
    timings.work(instruction_count(&module), "insts");
    if o.engine == Engine::Optimizing {
        let before = instruction_count(&module);
        timings.phase("optimize", || dream_opt::optimize(&mut module, &dream_opt::Opts::from_env()));
        timings.work(before, "insts");
    }
    if o.emit.contains(&Emit::Ir) {
        print!("{module}");
    }
    if o.engine == Engine::Interpreter {
        return interpret::run(&module);
    }
    let wants_program = o.run || o.output.is_some() || o.emit.contains(&Emit::Asm);
    if !wants_program && !o.emit.is_empty() {
        return Ok(ExitCode::SUCCESS);
    }
    let store = if let Cache::At(directory) = &o.cache { Some(Store::open(directory.join("store"), dream_store::compiler_identity())) } else { None };
    let code = timings.phase("codegen", || backend::compile(&module, o.engine, store.as_ref()))?;
    timings.work(code.iter().flatten().map(|c| c.bytes.len()).sum(), "bytes");
    if let Some(store) = store {
        timings.phase("store", || store.commit()).map_err(|e| format!("cannot write the definition store: {e}"))?;
    }
    if !wants_program {
        return finish(o, &timings);
    }
    let refs: Vec<_> = code.iter().map(|c| c.as_ref().map(CodeRef::from)).collect();
    let program = Program { module: &module, code: &refs, sources: &SourceMap::default() };
    let options = dream_link::Options { symbols: !o.strip, debug_info: false };
    let image = timings.phase("link", || dream_link::link(&program, options)).map_err(|e| e.to_string())?;
    timings.work(image.len(), "bytes");
    let output = o.output.clone().unwrap_or_else(|| std::env::temp_dir().join(format!("dream-ir-{}", std::process::id())));
    timings.phase("write", || dream_link::write_executable(&output, &image)).map_err(|e| format!("cannot write {}: {e}", output.display()))?;
    if o.emit.contains(&Emit::Asm) {
        print!("{}", process::disassemble(&output)?);
    }
    let code = finish(o, &timings)?;
    if o.run {
        return if o.output.is_some() { Err(process::replace_with(&output, &o.program_args)) } else { process::run_once(&output, &o.program_args) };
    }
    if o.output.is_none() {
        remove(&output)?;
    }
    Ok(code)
}

fn remove(path: &PathBuf) -> Result<(), String> {
    std::fs::remove_file(path).map_err(|e| format!("cannot remove {}: {e}", path.display()))
}

fn finish(o: &Options, timings: &Timings) -> Result<ExitCode, String> {
    if o.time {
        eprint!("{}", timings.table());
    }
    Ok(ExitCode::SUCCESS)
}
