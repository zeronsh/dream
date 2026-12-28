mod dense;
mod glue;
mod loader;
mod server;
mod watch;

use crate::cli::{Engine, Options};
use crate::driver::Project;
use crate::own_program;
use dream_cpu::CpuName;
use dream_ir::Module;
use dream_obj::{Os, extern_of};
use dream_thir::Program;
use glue::{Glue, OWN_MODULE};
use std::collections::BTreeSet;
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::{Arc, Condvar, Mutex};
use std::time::Duration;

const LOOKS_EVERY: Duration = Duration::from_millis(150);

pub struct Site {
    pub sources: PathBuf,
    pub built: PathBuf,
    pub name: String,
    pub state: Mutex<State>,
    pub changed: Condvar,
}

#[derive(Default)]
pub struct State {
    pub version: u64,
    pub is_broken: bool,
}

fn builder(o: &Options, module: &Path) -> Command {
    let given: Vec<OsString> = std::env::args_os().skip(2).collect();
    let mut kept = given.len() - o.program_args.len().min(given.len());
    if kept > 0 && given[kept - 1] == "--" {
        kept -= 1;
    }
    let mut command = Command::new(std::env::current_exe().unwrap_or_else(|_| "dream".into()));
    command.arg("build").args(["--output".as_ref(), module.as_os_str()]).args(&given[..kept]).stdin(Stdio::null());
    command
}

pub fn is_for(o: &Options) -> bool {
    o.target.os == Os::Web && o.engine != Engine::Interpreter
}

pub fn places_beside(output: &Path) -> [PathBuf; 2] {
    ["js", "d.ts"].map(|end| output.with_extension(end))
}

pub fn write_beside(program: &Program, module: &Module, output: &Path, cpu: CpuName, is_dense: bool) -> Result<(), String> {
    let asked: BTreeSet<(&str, &str)> = module.decls.iter().filter_map(|d| extern_of(&d.name)).map(|(name, of)| (of.unwrap_or(OWN_MODULE), name)).collect();
    let glue = Glue::of(program, |of, name| asked.contains(&(of, name)))?;
    let name = output.file_stem().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
    let own = asked.iter().filter(|a| a.0 == OWN_MODULE).map(|a| a.1).collect();
    if let Some(folder) = output.parent().filter(|f| !f.as_os_str().is_empty()) {
        std::fs::create_dir_all(folder).map_err(|e| format!("cannot make {}: {e}", folder.display()))?;
    }
    for (path, text) in places_beside(output).into_iter().zip([loader::write(&name, &own, &glue, cpu, is_dense), glue.types()]) {
        own_program::write_beside(&path, text.as_bytes())?;
    }
    Ok(())
}

pub fn run(o: &Options) -> Result<ExitCode, String> {
    let project = Project::locate(o)?;
    let module = project.output(o);
    let sources = if project.modules_root.as_os_str().is_empty() { PathBuf::from(".") } else { project.modules_root.clone() };
    let built = module.parent().unwrap_or(Path::new(".")).to_owned();
    let name = module.file_stem().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
    let site = Arc::new(Site { sources, built, name, state: Mutex::default(), changed: Condvar::new() });
    let address = server::start(site.clone())?;
    let mut seen = watch::Files::of(&site.sources);
    loop {
        let is_built = dream_base::par::with_the_room_of_helpers(|| builder(o, &module).status()).map_err(|e| format!("cannot start the compiler again: {e}"))?.success();
        let mut state = site.state.lock().unwrap();
        *state = State { version: state.version + 1, is_broken: !is_built };
        let is_first = state.version == 1;
        drop(state);
        site.changed.notify_all();
        if is_first {
            println!("{address}  builds again when a file changes, Ctrl+C ends it");
        } else if is_built {
            println!("built again");
        }
        seen = seen.wait_for_change(&site.sources, LOOKS_EVERY);
    }
}
