use crate::cli::{Cache, Emit, Engine, Options};
use crate::timing::Timings;
use crate::{generate, interpret, process};
use dream_base::SourceMap;
use dream_ir::{Inst, Module};
use dream_store::Store;
use std::path::PathBuf;
use std::process::ExitCode;

pub fn run(o: &Options) -> Result<ExitCode, String> {
    let [input] = &o.inputs[..] else { return Err("`dream ir` takes one file".into()) };
    generate::check_target(o)?;
    let mut timings = Timings::start(o.time);
    let text = std::fs::read_to_string(input).map_err(|e| format!("cannot read {}: {e}", input.display()))?;
    let mut module = timings.phase("parse", || dream_ir::parse::parse_module(&text)).map_err(|e| format!("{}: {e}", input.display()))?;
    timings.work(text.len(), "bytes");
    timings.phase("verify", || dream_ir::verify::module(&module)).map_err(|e| format!("{}: {e}", input.display()))?;
    timings.measured(|| generate::instruction_count(&module), "insts");
    generate::optimize(o, &mut module, &mut timings, false);
    if o.engine == Engine::Interpreter {
        return interpret::run(&module, &SourceMap::default(), &o.program_args, false, &|_| None);
    }
    let only_prints = !o.emit.is_empty() && !o.emit.contains(&Emit::Asm) && !o.run && o.output.is_none();
    if only_prints {
        return Ok(ExitCode::SUCCESS);
    }
    if o.target.os.is_apple() && has_system_calls(&module) {
        return Err(format!("{} makes system calls by the numbers of Linux, which mean other calls on macOS; use `--interp` or `--target=x86_64-linux`", input.display()));
    }
    let store = if let Cache::At(directory) = &o.cache { dream_store::compiler_identity().map(|id| Store::open(directory.join("store"), id)) } else { None };
    let output = o.output.clone().unwrap_or_else(|| std::env::temp_dir().join(format!("dream-ir-{}", std::process::id())));
    crate::driver::check_that_no_source_is_lost(o, input, &output)?;
    generate::executable(o, &module, &SourceMap::default(), store.as_ref(), &output, &mut timings)?;
    if let Some(store) = store {
        timings.phase("store", || store.commit()).map_err(|e| format!("cannot write the definition store: {e}"))?;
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

fn has_system_calls(module: &Module) -> bool {
    module.bodies.iter().flatten().any(|f| f.insts.iter().any(|i| matches!(i.op, Inst::Syscall(_))))
}
