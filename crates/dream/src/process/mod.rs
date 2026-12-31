#[cfg(unix)]
#[path = "unix.rs"]
mod system;
#[cfg(windows)]
#[path = "windows.rs"]
mod system;

pub use system::*;

use dream_base::located::PROJECT_LIES_AT;
use crate::cli::Options;
use dream_base::kept::Restart;
use dream_base::system::terminal;
use std::convert::Infallible;
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitCode, ExitStatus};
use std::sync::atomic::{AtomicI32, Ordering};
use std::time::{Duration, Instant};

pub const COMPILER: &str = "DREAM_COMPILER";
const PATIENCE: Duration = Duration::from_secs(5);

fn with_directory(program: &Path) -> PathBuf {
    if program.components().count() == 1 { Path::new(".").join(program) } else { program.into() }
}

static WHOLE_STATUS: AtomicI32 = AtomicI32::new(0);

pub fn code_of(status: i32) -> ExitCode {
    u8::try_from(status).map_or_else(
        |_| {
            WHOLE_STATUS.store(status, Ordering::Relaxed);
            ExitCode::FAILURE
        },
        ExitCode::from,
    )
}

pub fn number_of(code: ExitCode) -> i32 {
    match WHOLE_STATUS.load(Ordering::Relaxed) {
        whole if whole != 0 && code == ExitCode::FAILURE => whole,
        _ => (0..=u8::MAX).find(|c| ExitCode::from(*c) == code).map_or(crate::EXIT_INTERNAL.into(), i32::from),
    }
}

pub fn command(program: &Path, args: &[OsString]) -> Command {
    if crate::engine::is_module(program) {
        let _ = crate::own_program::keep_for_engine();
        return crate::engine::command(program, args);
    }
    let mut command = Command::new(dream_base::system::to_start(with_directory(program)));
    command.args(args).env_remove(crate::space::STEP).env_remove(crate::space::AGAIN).env_remove(crate::progress::PART).env_remove(crate::fallback::CAREFUL);
    if let Ok(compiler) = std::env::current_exe() {
        command.env(COMPILER, compiler);
    }
    command
}

pub fn when_written<T>(mut start: impl FnMut() -> std::io::Result<T>) -> std::io::Result<T> {
    let begin = Instant::now();
    loop {
        match dream_base::par::with_the_room_of_helpers(&mut start) {
            Err(e) if is_being_written(&e) && begin.elapsed() < PATIENCE => std::thread::sleep(Duration::from_millis(1)),
            other => return other,
        }
    }
}

pub fn start(command: &mut Command) -> std::io::Result<Child> {
    if !crate::progress::tests_are_told() {
        terminal::put_back();
    }
    let started = when_written(|| command.spawn());
    crate::own_program::has_started();
    started
}

pub fn run_to_its_end(command: &mut Command) -> std::io::Result<ExitStatus> {
    let is_told = crate::progress::tests_are_told();
    if is_told {
        terminal::leave_ends_to_a_program();
    }
    let ended = start(command).and_then(|mut child| {
        if is_told {
            terminal::it_is(child.id());
        }
        child.wait()
    });
    if is_told {
        crate::progress::after_tests(ended.as_ref().ok().and_then(ExitStatus::code));
        terminal::take_ends_again();
    }
    terminal::take_again();
    ended
}

pub fn replace_with(program: &Path, args: &[OsString]) -> String {
    let Err(error) = when_written(|| Err::<Infallible, _>(become_program(&mut command(program, args))));
    format!("cannot run {}: {error}", program.display())
}

pub fn passing_place(name: &str) -> PathBuf {
    std::env::temp_dir().join(format!("dream-{name}-{}", std::process::id()))
}

pub fn is_passing(o: &Options, program: &Path) -> bool {
    let name = program.file_name().unwrap_or_default().to_string_lossy();
    let is_of_this_process = ["", ".exe", ".wasm"].iter().filter_map(|end| name.strip_suffix(end)).any(|name| name.ends_with(&format!("-{}", std::process::id())));
    o.output.is_none() && program.parent() == Some(&std::env::temp_dir()) && is_of_this_process
}

fn remove(program: &Path) -> std::io::Result<()> {
    if program.extension().is_some_and(|end| end == "wasm") {
        let beside = crate::web::places_beside(program).into_iter().chain([program.with_added_extension("map")]);
        beside.for_each(|path| _ = std::fs::remove_file(path));
    }
    after_its_end(|| std::fs::remove_file(program))
}

pub fn forget_program(o: &Options, program: &Path) {
    if is_passing(o, program) {
        crate::own_program::let_go();
        let _ = remove(program);
    }
}

pub fn end_as(o: &Options, program: &Path) -> Result<ExitCode, String> {
    if is_passing(o, program) {
        return run_once(program, &o.program_args);
    }
    if !crate::progress::tests_are_told() {
        return Err(replace_with(program, &o.program_args));
    }
    run_to_its_end(&mut command(program, &o.program_args)).map(end_like).map_err(|e| format!("cannot run {}: {e}", program.display()))
}

pub fn restart_with(name: &str) -> Option<Restart> {
    let program = std::env::current_exe().ok()?;
    let told: Vec<(&str, String)> = [(name, "1".to_owned())].into_iter().chain(crate::progress::for_a_restart(true)).collect();
    Restart::new(&program, std::env::args_os(), &told)
}

pub unsafe fn take_told(name: &str) -> Option<OsString> {
    let told = std::env::var_os(name)?;
    unsafe { std::env::remove_var(name) };
    Some(told)
}

pub fn put_aside(text: &str) -> std::io::Result<std::fs::File> {
    use std::io::{Seek as _, Write as _};
    let path = std::env::temp_dir().join(format!("dream-{}", std::process::id()));
    let mut file = only_for_us().read(true).write(true).create_new(true).open(&path)?;
    std::fs::remove_file(&path)?;
    file.write_all(text.as_bytes())?;
    file.rewind()?;
    Ok(file)
}

pub fn read_again(text: &str) -> std::io::Result<()> {
    take_as_input(put_aside(text)?)
}

pub fn start_beside(name: &str, value: &str, input: std::fs::File) {
    if !dream_base::system::FORKS {
        let _ = input.unlock();
    }
    let Some(project) = dream_base::located::project() else { return };
    start_away_from_the_project(None, &[(name, value.as_ref()), (PROJECT_LIES_AT, project.as_os_str())], input);
}

fn start_away_from_the_project(args: Option<&[&str]>, told: &[(&str, &OsStr)], input: std::fs::File) {
    let started = std::env::current_exe().and_then(|program| start_apart(&program, args, told, crate::fallback::CAREFUL, input));
    drop(started);
}

pub fn start_maker(args: &[&str], place: std::fs::File) {
    if !dream_base::system::FORKS {
        let _ = place.unlock();
    }
    let jobs = dream_base::par::threads().to_string();
    start_away_from_the_project(Some(args), &[(dream_base::par::JOBS, OsStr::new(&jobs))], place);
}

pub fn start_over(with: &str) -> String {
    start_over_as(with, "1")
}

pub fn start_over_as(name: &str, value: &str) -> String {
    let mut command = Command::new(std::env::current_exe().unwrap_or_default());
    go_on_as(command.args(std::env::args_os().skip(1)).env(name, value))
}

pub fn go_on_as(command: &mut Command) -> String {
    use std::io::Write as _;
    let _ = std::io::stdout().flush();
    let error = become_program(command.envs(crate::progress::for_a_restart(dream_base::progress::has_a_line())));
    format!("cannot run {}: {error}", command.get_program().display())
}

pub fn disassemble(program: &Path) -> Result<String, String> {
    let output = Command::new("objdump").args(["-d", "-M", "intel", "--no-show-raw-insn"]).arg(program).output();
    let output = output.map_err(|e| format!("`--emit=asm` prints through objdump, which failed to start: {e}"))?;
    let text = String::from_utf8_lossy(&output.stdout);
    if !text.contains(">:\n") {
        let said = String::from_utf8_lossy(&output.stderr);
        return Err(format!("`--emit=asm` prints through objdump, and the one of this machine cannot read the program: {}", said.lines().rfind(|l| !l.is_empty()).unwrap_or("it found no code")));
    }
    Ok(text.split("\n\n").filter(|part| part.contains(">:\n") && !part.contains("<_start>:")).map(|part| format!("{}\n", part.trim_end())).collect::<Vec<_>>().join("\n"))
}

pub fn run_once(program: &Path, args: &[OsString]) -> Result<ExitCode, String> {
    let status = run_to_its_end(&mut command(program, args));
    crate::own_program::let_go();
    remove(program).map_err(|e| format!("cannot remove {}: {e}", program.display()))?;
    let status = status.map_err(|e| format!("cannot run {}: {e}", program.display()))?;
    Ok(ExitCode::from(status_of(status) as u8))
}
