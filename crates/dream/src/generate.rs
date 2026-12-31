use crate::{apk, backend, bundle, debugger, engine, fallback, own_program, web};
use crate::foreign::{Linked, goes_into_a_host, is_archive, is_library, is_object, tell_of_another_kind};
use crate::cli::{Command, Emit, Engine, Options, Style};
use crate::modules::Stamp;
use crate::process;
use crate::timing::Timings;
use dream_base::{Hash128, SourceMap};
use dream_ir::Module;
use dream_obj::{Arch, Form, Os, Target};
use dream_opt::Kept;
use dream_link::{Pieces, Program};
use dream_store::{Kind, Store};
use dream_thir::{Body, DefId, Ty};
use dream_x64::obj::Code;
use std::path::{Path, PathBuf};

pub fn check_target(o: &Options) -> Result<(), String> {
    let target = o.target;
    let runs = matches!(o.command, Command::Run | Command::Test | Command::Bench) && !o.no_run || o.run;
    if let Some(file) = o.output.as_deref().filter(|f| is_library(target, f)) {
        let known: &[&str] = match target.plain() {
            Target::X64_LINUX | Target::A64_LINUX | Target::RV64_LINUX | Target::X64_FREEBSD | Target::A64_FREEBSD => &["so", "a"],
            Target::A64_ANDROID | Target::X64_ANDROID => &["so"],
            Target::A64_MACOS => &["dylib", "so", "a"],
            Target::X64_WINDOWS => &["dll", "lib", "a", "obj", "o"],
            _ => &[],
        };
        if !file.extension().is_some_and(|e| known.iter().any(|k| e.eq_ignore_ascii_case(k))) {
            return Err(format!("this compiler does not make such a library for {target}: {}", file.display()));
        }
        if o.engine == Engine::Interpreter || runs {
            return Err(format!("{} is a library, and only `dream build` makes one", file.display()));
        }
    }
    bundle::check(o)?;
    apk::check(o)?;
    if apk::is_app(o) && (runs || o.engine == Engine::Interpreter) {
        return Err(format!("{} is a package that a phone installs, and only `dream build` makes one", o.output.as_deref().unwrap_or(Path::new("")).display()));
    }
    if o.engine == Engine::Interpreter {
        return Ok(());
    }
    if target.is_wasm() && (o.count_checks || o.fuzz || o.emit.contains(&Emit::Asm)) {
        return Err(format!("`--count-checks`, `--fuzz` and `--emit=asm` do not know programs for {target}"));
    }
    if target.is_bare() && o.command == Command::Test {
        return Err(format!("tests need a system that tells what they found, and {target} is none: run them for another target"));
    }
    if (target.arch != Arch::X64 || target.os == Os::Windows) && o.validate {
        return Err(format!("`--validate` does not know the machine code of {target} yet"));
    }
    if runs {
        debugger::check(o)?;
    }
    if runs && target.is_wasm() {
        if o.command == Command::Test && target.os == Os::Web && o.diagnostics == Some(Style::Json) {
            return Err(format!("a program for {target} cannot see how its tests are to be reported: leave out the option, or use --target=wasm32-wasi"));
        }
        return if o.command == Command::Run && target.os == Os::Web { Ok(()) } else { engine::find(target.os == Os::Web).map_err(Into::into) };
    }
    if runs && target.plain() != Target::host() {
        return Err(format!("programs for {target} do not run on this machine ({}); `dream build --target={target}` writes one", Target::host()));
    }
    Ok(())
}

pub fn instruction_count(m: &Module) -> usize {
    m.bodies.iter().flatten().flat_map(|f| f.blocks.iter()).map(|b| b.insts.len() + 1).sum()
}

pub fn opt_options(o: &Options) -> dream_opt::Opts<'_> {
    dream_opt::Opts { cpu: o.cpu.get(), small: o.small, check_laws: o.check_facts, traps_return: o.target.form == Form::Library, ..dream_opt::Opts::from_env() }
}

pub struct Bodies<'s>(&'s Store);
impl dream_opt::stored::Bodies for Bodies<'_> {
    fn get(&self, key: Hash128) -> Option<&[u8]> {
        self.0.get(dream_store::key(Kind::Body, key))
    }
    fn put(&self, key: Hash128, body: &[u8]) {
        self.0.put(dream_store::key(Kind::Body, key), body);
    }
}

pub struct WithShaders<'a> {
    bodies: dream_prove::OnDemand<'a>,
    store: Option<&'a Store>,
}
impl<'a> WithShaders<'a> {
    pub fn of(program: &'a dream_thir::Program, store: Option<&'a Store>) -> WithShaders<'a> {
        WithShaders { bodies: dream_prove::OnDemand::new(program), store }
    }
}
impl dream_thir::Bodies for WithShaders<'_> {
    fn body(&self, d: DefId) -> Option<&Body> {
        self.bodies.body(d)
    }
    fn contract(&self, d: DefId) -> Option<&Body> {
        self.bodies.contract(d)
    }
    fn is_there(&self, d: DefId) -> bool {
        self.bodies.is_there(d)
    }
    fn hidden(&self, d: DefId) -> Option<Ty> {
        self.bodies.hidden(d)
    }
    fn facts(&self, d: DefId) -> &[u8] {
        self.bodies.facts(d)
    }
    fn finished_shader(&self, key: Hash128) -> Option<&[u8]> {
        self.store?.get(dream_store::key(Kind::Shader, key))
    }
    fn keep_shader(&self, key: Hash128, finished: &[u8]) {
        if let Some(store) = self.store {
            store.put(dream_store::key(Kind::Shader, key), finished);
        }
    }
}

pub fn optimize(o: &Options, module: &mut Module, sources: &SourceMap, store: Option<&Store>, timings: &mut Timings, keep: bool) -> Option<Kept> {
    let mut kept = None;
    if o.engine == Engine::Optimizing {
        let before = instruction_count(module);
        let bodies = store.map(Bodies);
        let mut options = dream_opt::Opts { bodies: bodies.as_ref().map(|b| b as &dyn dream_opt::stored::Bodies), ..opt_options(o) };
        let seen = o.emit.contains(&Emit::Loops).then(crate::loops::Seen::default);
        let look = |_: &Module, _, pass: &str, before: &dream_ir::Function, after: &dream_ir::Function| {
            seen.iter().for_each(|s| s.look(pass, before, after));
            Ok(())
        };
        if seen.is_some() {
            options.validate = Some(&look);
        }
        let stats;
        (stats, kept) = timings.phase("optimize", || fallback::watched(o, || optimized(module, &mut options, keep)));
        timings.work(before, "insts");
        if options.time {
            crate::progress::tell(&stats.timing.to_string());
        }
        print!("{}", seen.map(|s| s.told(sources)).unwrap_or_default());
    }
    if o.emit.contains(&Emit::Ir) {
        print!("{module}");
    }
    kept
}

fn optimized(module: &mut Module, options: &mut dream_opt::Opts, keep: bool) -> (dream_opt::Stats, Option<Kept>) {
    if fallback::is_all_plain() {
        options.level = 0;
    }
    let aside = if fallback::has_plain_functions() { dream_opt::aside::set_aside(module, options, fallback::is_plain) } else { None };
    let made = dream_opt::optimize_and_keep(module, options, keep);
    aside.into_iter().for_each(|a| a.put_back(module));
    made
}

const MOST_TRIED_TWICE: usize = 10000;

fn may_be_smaller_as_fast(o: &Options, bytes: usize) -> bool {
    let least = if o.target.os.is_apple() { 32 << 10 } else { 0 };
    o.small && o.engine == Engine::Optimizing && bytes < least + (24 << 10)
}

pub fn is_built_anew_as_fast(o: &Options, program: &Program<'_>, output: &Path, timings: &mut Timings) -> Result<bool, String> {
    let bytes = program.code.iter().flatten().map(|c| c.bytes.len()).sum::<usize>();
    Ok(may_be_smaller_as_fast(o, bytes / 2) && may_be_smaller_as_fast(o, size_of_what_runs(o, program, output, timings)?))
}

pub type Again = (Module, Option<dream_lower::Kept>);

pub struct Smaller<'a> {
    pub o: &'a Options,
    pub sources: &'a SourceMap,
    pub store: Option<&'a Store>,
    pub output: &'a Path,
}

impl Smaller<'_> {
    pub fn way(&self, module: &mut Module, keep: bool, lower: impl FnOnce(&Options, &mut Timings) -> Option<Again>, timings: &mut Timings) -> Result<Option<(Options, Option<dream_lower::Kept>)>, String> {
        let o = self.o;
        if !o.small || o.engine != Engine::Optimizing || instruction_count(module) > MOST_TRIED_TWICE {
            if !keep {
                optimize(o, module, self.sources, self.store, timings, false);
            }
            return Ok(None);
        }
        let small = self.tried(o, module.clone(), timings)?;
        let way = Options { small: false, ..o.clone() };
        let again = if may_be_smaller_as_fast(o, small.0) { lower(&way, timings) } else { None };
        let mut chosen = None;
        if let Some((lowered, kept)) = again {
            let given = keep.then(|| lowered.clone());
            let fast = self.tried(&way, lowered, timings)?;
            if fast.0 < small.0 {
                *module = given.unwrap_or(fast.1);
                chosen = Some((way, kept));
            }
        }
        if chosen.is_none() && !keep {
            *module = small.1;
        }
        if !keep && o.emit.contains(&Emit::Ir) {
            print!("{module}");
        }
        Ok(chosen)
    }

    fn tried(&self, o: &Options, mut module: Module, timings: &mut Timings) -> Result<(usize, Module), String> {
        let o = Options { emit: vec![], ..o.clone() };
        optimize(&o, &mut module, self.sources, self.store, timings, false);
        Ok((size(&o, &module, self.sources, self.output, timings)?, module))
    }
}

fn size(o: &Options, module: &Module, sources: &SourceMap, output: &Path, timings: &mut Timings) -> Result<usize, String> {
    if o.target.is_wasm() {
        return Ok(web_module(&stripped(o), module, sources, None, timings)?.module.len());
    }
    let linked = Linked::of(o, module, output)?;
    let code = timings.phase("codegen", || fallback::watched(o, || backend::compile(module, o.target, o.engine, o.cpu, o.small, None)))?;
    let program = Program { target: o.target, module, code: &code, cut: &[], sources, needs: linked.needs() };
    size_of_what_runs(o, &program, output, timings)
}

fn stripped(o: &Options) -> Options {
    Options { strip: true, ..o.clone() }
}

fn size_of_what_runs(o: &Options, program: &Program<'_>, output: &Path, timings: &mut Timings) -> Result<usize, String> {
    let pieces = timings.phase("index", || Pieces::new(program, false));
    Ok(image(&stripped(o), program, &pieces, output, timings)?.len())
}

pub fn executable(o: &Options, module: &Module, sources: &SourceMap, store: Option<&Store>, output: &Path, timings: &mut Timings) -> Result<(Stamp, Vec<Option<Code>>, Pieces), String> {
    let linked = Linked::of(o, module, output)?;
    let code = timings.phase("codegen", || fallback::watched(o, || backend::compile(module, o.target, o.engine, o.cpu, o.small, store.filter(|_| !o.validate))))?;
    backend::keep_promises(module, o.target, o.engine, &code)?;
    timings.measured(|| code.iter().flatten().map(|c| c.bytes.len()).sum(), "bytes");
    if o.validate {
        let report = timings.phase("validate", || backend::validate(module, o.target, o.engine, o.cpu.get(), &code))?;
        crate::progress::tell(&report.to_string());
    }
    let program = Program { target: o.target, module, code: &code, cut: &[], sources, needs: linked.needs() };
    let pieces = timings.phase("index", || Pieces::new(&program, has_debug_info(o)));
    let stamp = link(o, &program, &pieces, output, timings)?;
    Ok((stamp, code, pieces))
}

fn place_of_map(o: &Options, output: &Path) -> Option<PathBuf> {
    has_debug_info(o).then(|| output.with_added_extension("map"))
}

pub fn made_with(o: &Options, program: &Path) -> Vec<Stamp> {
    let mut all = bundle::made_around(o, program);
    if o.target.is_wasm() {
        all.extend(place_of_map(o, program));
    }
    if o.target.os == Os::Web {
        all.extend(web::places_beside(program));
    }
    all.iter().map(|p| own_program::stamp_beside(p)).collect()
}

pub fn web_assembly(o: &Options, module: &Module, sources: &SourceMap, output: &Path, timings: &mut Timings) -> Result<Stamp, String> {
    let map = place_of_map(o, output);
    let written = web_module(o, module, sources, map.as_deref(), timings)?;
    let stamp = write_image(o, output, &written.module, timings)?;
    if let (Some(path), Some(map)) = (place_of_map(o, &stamp.path), written.map) {
        own_program::write_beside(&path, map.as_bytes())?;
    }
    Ok(stamp)
}

fn web_module(o: &Options, module: &Module, sources: &SourceMap, map: Option<&Path>, timings: &mut Timings) -> Result<dream_wasm::Written, String> {
    let url = map.and_then(Path::file_name).map(|name| name.to_string_lossy());
    let options = dream_wasm::Options { names: !o.strip, map: url.as_deref(), is_command: o.target.os == Os::Wasi, small: o.small, features: o.cpu.features(), ..Default::default() };
    let pausable = timings.phase("pauses", || {
        fallback::watched(o, || {
            dream_opt::pause::may_switch_stacks(module).then(|| {
                let mut m = module.clone();
                dream_opt::pause::make_pausable(&mut m, o.target.os == Os::Web);
                m
            })
        })
    });
    let program = dream_wasm::Program { module: pausable.as_ref().unwrap_or(module), sources };
    let written = timings.phase("codegen", || fallback::watched(o, || dream_wasm::write(&program, options)))?;
    timings.work(written.module.len(), "bytes");
    Ok(written)
}

fn has_debug_info(o: &Options) -> bool {
    o.debug_info.unwrap_or(o.engine != Engine::Optimizing) && !o.strip
}

pub fn link(o: &Options, program: &Program<'_>, pieces: &Pieces, output: &Path, timings: &mut Timings) -> Result<Stamp, String> {
    if dream_opt::checks_itself() {
        timings.phase("follow", || backend::follow(program.module, o.target, o.engine, o.cpu.get(), program.code))?;
    }
    let image = image(o, program, pieces, output, timings)?;
    let image = if apk::is_app(o) { timings.phase("package", || apk::package(o, &program.needs, &image, output))? } else { image };
    let stamp = write_image(o, output, &image, timings)?;
    if o.emit.contains(&Emit::Asm) {
        print!("{}", process::disassemble(output)?);
    }
    Ok(stamp)
}

pub fn is_before_avx(o: &Options) -> bool {
    backend::is_before_avx(o.target, o.cpu)
}

fn image(o: &Options, program: &Program<'_>, pieces: &Pieces, output: &Path, timings: &mut Timings) -> Result<Vec<u8>, String> {
    let cpu = if o.engine == Engine::Optimizing || is_before_avx(o) { o.cpu } else { o.target.baseline_name() };
    let options = dream_link::Options { compiled_for: cpu.as_str(), needs: dream_codegen::features_used(o.target.arch, cpu.features()), symbols: !o.strip, debug_info: has_debug_info(o), flat: o.target.is_bare() && output.extension().is_some_and(|e| e == "bin"), relax: o.engine == Engine::Optimizing, few_pages: o.small, keeps_in_pages: o.engine == Engine::Optimizing && !o.small };
    let image = timings.phase("link", || match goes_into_a_host(o.target, output) {
        true if is_object(output) => dream_link::link_object(program, pieces, options),
        is_one if is_one || is_archive(output) => dream_link::link_archive(program, pieces, options),
        _ => dream_link::link_pieces(program, pieces, options),
    }).map_err(|e| e.to_string())?;
    timings.work(image.len(), "bytes");
    Ok(image)
}

fn is_module(output: &Path) -> bool {
    output.extension().is_some_and(|e| e == "wasm")
}

fn write_image(o: &Options, output: &Path, image: &[u8], timings: &mut Timings) -> Result<Stamp, String> {
    let cannot_write = |e: std::io::Error| format!("cannot write {}: {e}", output.display());
    timings.phase("write", || write_where_it_belongs(o, output, image)).map_err(cannot_write)
}

pub fn write_where_it_belongs(o: &Options, output: &Path, image: &[u8]) -> std::io::Result<Stamp> {
    if let Some(directory) = output.parent().filter(|d| !d.as_os_str().is_empty()) {
        std::fs::create_dir_all(directory)?;
    }
    if goes_into_a_host(o.target, output) {
        tell_of_another_kind(output, false);
    }
    own_program::write(o, output, image, is_library(o.target, output) || is_module(output) || apk::is_package(output))
}
