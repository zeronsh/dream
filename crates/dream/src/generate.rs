use crate::backend;
use crate::cli::{Command, Emit, Engine, Options};
use crate::modules::{FileState, Stamp};
use crate::process;
use crate::timing::Timings;
use dream_base::SourceMap;
use dream_cpu::Cpu;
use dream_ir::Module;
use dream_obj::{Arch, Target};
use dream_opt::Kept;
use dream_link::{Pieces, Program};
use dream_store::Store;
use dream_x64::obj::Code;
use std::path::Path;

pub fn check_target(o: &Options) -> Result<(), String> {
    let target = o.target;
    if o.engine == Engine::Interpreter {
        return Ok(());
    }
    if target.arch == Arch::A64 && o.engine == Engine::Optimizing {
        return Err(format!("optimized builds (`-O`) do not exist for {target} yet; build without `-O`, or with `--target={}`", Target::X64_LINUX));
    }
    if target.arch == Arch::A64 && o.validate {
        return Err(format!("`--validate` does not know the machine code of {target} yet"));
    }
    let runs = matches!(o.command, Command::Run | Command::Test | Command::Bench) && !o.no_run || o.run;
    if runs && target != Target::host() {
        return Err(format!("programs for {target} do not run on this machine ({}); `dream build --target={target}` writes one", Target::host()));
    }
    Ok(())
}

pub fn instruction_count(m: &Module) -> usize {
    m.bodies.iter().flatten().flat_map(|f| f.blocks.iter()).map(|b| b.insts.len() + 1).sum()
}

pub fn opt_options(o: &Options) -> dream_opt::Opts<'_> {
    dream_opt::Opts { cpu: o.cpu, check_laws: o.check_facts, ..dream_opt::Opts::from_env() }
}

pub fn optimize(o: &Options, module: &mut Module, timings: &mut Timings, keep: bool) -> Option<Kept> {
    let mut kept = None;
    if o.engine == Engine::Optimizing {
        let before = instruction_count(module);
        let options = opt_options(o);
        let stats;
        (stats, kept) = timings.phase("optimize", || dream_opt::optimize_and_keep(module, &options, keep));
        timings.work(before, "insts");
        if options.time {
            eprint!("{}", stats.timing);
        }
    }
    if o.emit.contains(&Emit::Ir) {
        print!("{module}");
    }
    kept
}

pub fn executable(o: &Options, module: &Module, sources: &SourceMap, store: Option<&Store>, output: &Path, timings: &mut Timings) -> Result<(Stamp, Vec<Option<Code>>, Pieces), String> {
    let code = timings.phase("codegen", || backend::compile(module, o.target, o.engine, o.cpu, store.filter(|_| !o.validate)))?;
    timings.work(code.iter().flatten().map(|c| c.bytes.len()).sum(), "bytes");
    if o.validate {
        let report = timings.phase("validate", || backend::validate(module, o.engine, o.cpu, &code))?;
        eprint!("{report}");
    }
    let program = Program { target: o.target, module, code: &code, sources };
    let pieces = timings.phase("index", || Pieces::new(&program, has_debug_info(o)));
    let stamp = link(o, &program, &pieces, output, timings)?;
    Ok((stamp, code, pieces))
}

fn has_debug_info(o: &Options) -> bool {
    o.debug_info.unwrap_or(o.engine != Engine::Optimizing) && !o.strip
}

pub fn link(o: &Options, program: &Program<'_>, pieces: &Pieces, output: &Path, timings: &mut Timings) -> Result<Stamp, String> {
    let cpu = if o.engine == Engine::Optimizing { o.cpu } else { Cpu::baseline() };
    let options = dream_link::Options { compiled_for: &cpu.name, needs: dream_codegen::features_used(cpu), symbols: !o.strip, debug_info: has_debug_info(o) };
    let image = timings.phase("link", || dream_link::link_pieces(program, pieces, options)).map_err(|e| e.to_string())?;
    timings.work(image.len(), "bytes");
    let cannot_write = |e: std::io::Error| format!("cannot write {}: {e}", output.display());
    let written = timings.phase("write", || {
        if let Some(directory) = output.parent().filter(|d| !d.as_os_str().is_empty()) {
            std::fs::create_dir_all(directory)?;
        }
        dream_link::write_executable(output, &image)
    }).map_err(cannot_write)?;
    if o.emit.contains(&Emit::Asm) {
        print!("{}", process::disassemble(output)?);
    }
    Ok(Stamp { path: output.into(), state: FileState::from(&written) })
}
