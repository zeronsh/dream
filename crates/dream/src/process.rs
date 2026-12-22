use crate::cli::Options;
use dream_base::kept::Restart;
use std::ffi::OsString;
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

fn with_directory(program: &Path) -> PathBuf {
    if program.components().count() == 1 { Path::new(".").join(program) } else { program.into() }
}

pub fn command(program: &Path, args: &[OsString]) -> Command {
    let mut command = Command::new(with_directory(program));
    command.args(args);
    command
}

pub fn replace_with(program: &Path, args: &[OsString]) -> String {
    let error = command(program, args).exec();
    format!("cannot run {}: {error}", program.display())
}

pub fn passing_place(name: &str) -> PathBuf {
    std::env::temp_dir().join(format!("dream-{name}-{}", std::process::id()))
}

fn is_passing(o: &Options, program: &Path) -> bool {
    o.output.is_none() && program.parent() == Some(&std::env::temp_dir()) && program.to_string_lossy().ends_with(&format!("-{}", std::process::id()))
}

pub fn forget_program(o: &Options, program: &Path) {
    if is_passing(o, program) {
        let _ = std::fs::remove_file(program);
    }
}

pub fn end_as(o: &Options, program: &Path) -> Result<ExitCode, String> {
    if is_passing(o, program) { run_once(program, &o.program_args) } else { Err(replace_with(program, &o.program_args)) }
}

pub fn restart_with(name: &str) -> Option<Restart> {
    let program = std::env::current_exe().ok()?;
    let environment = std::env::vars_os().filter(|v| v.0 != name).chain([(name.into(), "1".into())]);
    Restart::new(&program, std::env::args_os(), environment)
}

pub fn put_aside(text: &str) -> std::io::Result<std::fs::File> {
    use std::io::{Seek as _, Write as _};
    use std::os::unix::fs::OpenOptionsExt as _;
    let path = std::env::temp_dir().join(format!("dream-{}", std::process::id()));
    let mut file = std::fs::File::options().read(true).write(true).create_new(true).mode(0o600).open(&path)?;
    std::fs::remove_file(&path)?;
    file.write_all(text.as_bytes())?;
    file.rewind()?;
    Ok(file)
}

unsafe extern "C" {
    fn dup2(from: i32, to: i32) -> i32;
}

pub fn read_again(text: &str) -> std::io::Result<()> {
    use std::os::fd::AsRawFd as _;
    let file = put_aside(text)?;
    if unsafe { dup2(file.as_raw_fd(), 0) } == 0 { Ok(()) } else { Err(std::io::Error::last_os_error()) }
}

pub fn start_beside(name: &str, value: &str, input: std::fs::File) {
    let nothing = std::process::Stdio::null;
    let started = std::env::current_exe().and_then(|program| Command::new(program).args(std::env::args_os().skip(1)).env(name, value).stdin(input).stdout(nothing()).stderr(nothing()).process_group(0).spawn());
    drop(started);
}

pub fn start_over(with: &str) -> String {
    start_over_as(with, "1")
}

pub fn start_over_as(name: &str, value: &str) -> String {
    use std::io::Write as _;
    let _ = std::io::stdout().flush();
    let program = std::env::current_exe().unwrap_or_default();
    let error = Command::new(&program).args(std::env::args_os().skip(1)).env(name, value).exec();
    format!("cannot run {}: {error}", program.display())
}

pub fn disassemble(program: &Path) -> Result<String, String> {
    let output = Command::new("objdump").args(["-d", "-M", "intel", "--no-show-raw-insn"]).arg(program).output();
    let output = output.map_err(|e| format!("`--emit=asm` prints through objdump, which failed to start: {e}"))?;
    let text = String::from_utf8_lossy(&output.stdout);
    Ok(text.split("\n\n").filter(|part| part.contains(">:\n") && !part.contains("<_start>:")).map(|part| format!("{}\n", part.trim_end())).collect::<Vec<_>>().join("\n"))
}

pub fn run_once(program: &Path, args: &[OsString]) -> Result<ExitCode, String> {
    let status = command(program, args).status();
    std::fs::remove_file(program).map_err(|e| format!("cannot remove {}: {e}", program.display()))?;
    let status = status.map_err(|e| format!("cannot run {}: {e}", program.display()))?;
    Ok(ExitCode::from(status.code().unwrap_or_else(|| 128 + status.signal().unwrap_or(0)) as u8))
}
