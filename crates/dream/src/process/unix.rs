use std::ffi::{OsStr, OsString};
use std::fs::{File, OpenOptions};
use std::io::{Error, ErrorKind, Result};
use std::os::fd::{AsRawFd, FromRawFd};
use std::os::unix::ffi::OsStringExt;
use std::os::unix::fs::OpenOptionsExt;
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitCode, ExitStatus};
use std::time::Duration;

pub const NOWHERE: &str = "/dev/null";
const KEPT_FILE: i32 = 3;
const KILL: i32 = 9;
const PEAK_IN_A_KILOBYTE: i64 = if cfg!(target_os = "macos") { 1024 } else { 1 };

#[repr(C)]
#[derive(Default)]
struct Usage {
    user: [i64; 2],
    system: [i64; 2],
    peak: i64,
    rest: [i64; 13],
}

unsafe extern "C" {
    fn dup(file: i32) -> i32;
    fn dup2(from: i32, to: i32) -> i32;
    fn waitpid(process: i32, status: *mut i32, options: i32) -> i32;
    fn wait4(process: i32, status: *mut i32, options: i32, usage: *mut Usage) -> i32;
    safe fn kill(pid: i32, signal: i32) -> i32;
}

pub fn become_program(command: &mut Command) -> Error {
    command.exec()
}

pub fn is_being_written(e: &Error) -> bool {
    e.kind() == ErrorKind::ExecutableFileBusy
}

pub fn file_to_lock(folder: &std::path::Path) -> Result<File> {
    File::open(folder)
}

pub fn leave_open(file: &File) -> Result<()> {
    if unsafe { dup(file.as_raw_fd()) } < 0 { Err(Error::last_os_error()) } else { Ok(()) }
}

pub fn status_of(status: ExitStatus) -> i32 {
    status.code().unwrap_or_else(|| 128 + status.signal().unwrap_or(0))
}

pub fn end_like(status: ExitStatus) -> ExitCode {
    if let Some(signal) = status.signal() {
        dream_base::system::terminal::end_of(signal);
    }
    super::code_of(status_of(status))
}

pub fn after_its_end(run: impl Fn() -> Result<()>) -> Result<()> {
    run()
}

pub fn only_for_us() -> OpenOptions {
    let mut options = File::options();
    options.mode(0o600);
    options
}

pub fn take_as_input(file: File) -> Result<()> {
    if unsafe { dup2(file.as_raw_fd(), 0) } == 0 { Ok(()) } else { Err(Error::last_os_error()) }
}
pub fn input_as_file() -> File {
    unsafe { File::from_raw_fd(0) }
}

pub fn on_its_own(command: &mut Command) -> &mut Command {
    command.process_group(0)
}
pub fn start_apart(program: &Path, args: Option<&[&str]>, told: &[(&str, &OsStr)], without: &str, input: File) -> Result<()> {
    let nothing = std::process::Stdio::null;
    let mut command = Command::new(program);
    match args {
        Some(args) => command.args(args),
        None => command.args(std::env::args_os().skip(1)),
    };
    command.envs(told.iter().copied()).env_remove(without).current_dir(program.parent().unwrap_or(Path::new("/"))).stdin(input).stdout(nothing()).stderr(nothing());
    on_its_own(&mut command).spawn().map(drop)
}
pub fn kill_group(child: &mut Child) {
    kill(-(child.id() as i32), KILL);
}

pub fn give_file(file: &File, number: i32) -> Result<()> {
    if unsafe { dup2(file.as_raw_fd(), number) } < 0 { Err(Error::last_os_error()) } else { Ok(()) }
}

pub fn path_from_bytes(bytes: Vec<u8>) -> PathBuf {
    PathBuf::from(OsString::from_vec(bytes))
}

pub fn memory_is_short() -> bool {
    let text = std::fs::read_to_string("/proc/meminfo").unwrap_or_default();
    let field = |name: &str| text.lines().find_map(|l| l.strip_prefix(name)?.split_whitespace().next()?.parse::<u64>().ok());
    matches!((field("MemAvailable:"), field("MemTotal:")), (Some(left), Some(all)) if left < all / 8)
}

pub struct Used {
    pub user: Duration,
    pub system: Duration,
    pub peak_kilobytes: i64,
}
pub fn wait_and_measure(child: Child) -> std::result::Result<Used, String> {
    let (mut status, mut usage) = (0, Usage::default());
    while unsafe { wait4(child.id() as i32, &mut status, 0, &mut usage) } < 0 {
        let error = Error::last_os_error();
        if error.kind() != ErrorKind::Interrupted {
            return Err(format!("cannot wait for the program: {error}"));
        }
    }
    if status != 0 {
        return Err(match status & 0x7f {
            0 => format!("the program failed with exit status {}", status >> 8 & 0xff),
            signal => format!("the program was killed by signal {signal}"),
        });
    }
    let time = |t: [i64; 2]| Duration::new(t[0] as u64, t[1] as u32 * 1000);
    Ok(Used { user: time(usage.user), system: time(usage.system), peak_kilobytes: usage.peak / PEAK_IN_A_KILOBYTE })
}

pub fn wait_for_any() -> Option<(i32, i32)> {
    let mut status = 0;
    loop {
        let child = unsafe { waitpid(-1, &mut status, 0) };
        if child > 0 {
            return Some((child, status));
        }
        if Error::last_os_error().kind() != ErrorKind::Interrupted {
            return None;
        }
    }
}

pub fn go_on_apart(file: File, process_goes_on: bool, run: impl FnOnce(File)) {
    let child = dream_base::par::fork();
    if child == 0 {
        crate::own_program::let_go();
    }
    if child > 0 && process_goes_on {
        unsafe { waitpid(child, std::ptr::null_mut(), 0) };
    }
    if child != 0 {
        return;
    }
    unsafe {
        if process_goes_on && dream_base::par::fork() != 0 {
            dream_base::system::leave_at_once(0);
        }
        if file.as_raw_fd() != KEPT_FILE {
            dup2(file.as_raw_fd(), KEPT_FILE);
        }
        if let Ok(nowhere) = File::options().read(true).write(true).open(NOWHERE) {
            (0..3).for_each(|f| {
                dup2(nowhere.as_raw_fd(), f);
            });
        }
        dream_base::system::close_files_from(KEPT_FILE + 1);
        run(File::from_raw_fd(KEPT_FILE));
        dream_base::system::leave_at_once(0);
    }
}
