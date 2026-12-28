pub use dream_base::system::start_apart;
use std::ffi::{OsString, c_void};
use std::fs::{File, OpenOptions};
use std::io::{Error, ErrorKind, Result};
use std::os::windows::io::{AsRawHandle, FromRawHandle, IntoRawHandle};
use std::os::windows::process::CommandExt;
use std::path::PathBuf;
use std::process::{Child, Command, ExitStatus};
use std::time::Duration;

pub const NOWHERE: &str = "NUL";

type Handle = *mut c_void;
type Bool = i32;

#[repr(C)]
#[derive(Default)]
struct Counters {
    size: u32,
    faults: u32,
    peak: usize,
    rest: [usize; 7],
}
#[repr(C)]
#[derive(Default)]
struct MemoryStatus {
    size: u32,
    load: u32,
    all: u64,
    left: u64,
    rest: [u64; 5],
}

#[link(name = "kernel32")]
unsafe extern "system" {
    fn SetStdHandle(which: u32, handle: Handle) -> Bool;
    fn GetStdHandle(which: u32) -> Handle;
    fn SetHandleInformation(handle: Handle, what: u32, flags: u32) -> Bool;
    fn SetConsoleCtrlHandler(handler: *const c_void, add: Bool) -> Bool;
    fn GetProcessTimes(process: Handle, created: *mut u64, ended: *mut u64, system: *mut u64, user: *mut u64) -> Bool;
    fn K32GetProcessMemoryInfo(process: Handle, into: *mut Counters, size: u32) -> Bool;
    fn GlobalMemoryStatusEx(into: *mut MemoryStatus) -> Bool;
}

const INPUT: u32 = -10i32 as u32;
const DETACHED: u32 = 8;
const NEW_GROUP: u32 = 0x200;

unsafe extern "system" fn is_not_for_us(_: u32) -> Bool {
    1
}
pub fn leave_interrupts_to_the_program() {
    unsafe { SetConsoleCtrlHandler(is_not_for_us as *const c_void, 1) };
}

pub fn become_program(command: &mut Command) -> Error {
    leave_interrupts_to_the_program();
    match super::run_to_its_end(command) {
        Ok(status) => dream_base::system::leave(status_of(status)),
        Err(e) => e,
    }
}

pub fn is_being_written(e: &Error) -> bool {
    const IN_USE: i32 = 32;
    e.raw_os_error() == Some(IN_USE)
}

pub fn file_to_lock(folder: &std::path::Path) -> Result<File> {
    let mut h = dream_base::StableHasher::default();
    h.bytes(dream_base::system::whole(folder)?.as_os_str().as_encoded_bytes());
    let name = format!("dream-folder-{:?}", h.finish());
    File::options().read(true).write(true).create(true).truncate(false).open(std::env::temp_dir().join(name))
}

pub fn leave_open(_: &File) -> Result<()> {
    Ok(())
}

pub fn status_of(status: ExitStatus) -> i32 {
    status.code().unwrap_or(1)
}

pub fn end_like(status: ExitStatus) -> std::process::ExitCode {
    super::code_of(status_of(status))
}

pub fn after_its_end(run: impl Fn() -> Result<()>) -> Result<()> {
    const TURNS: u32 = 9;
    for turn in 0..TURNS {
        match run() {
            Err(e) if e.kind() != ErrorKind::NotFound => std::thread::sleep(Duration::from_millis(1 << turn)),
            done => return done,
        }
    }
    run()
}

pub fn only_for_us() -> OpenOptions {
    File::options()
}

pub fn take_as_input(file: File) -> Result<()> {
    if unsafe { SetStdHandle(INPUT, file.into_raw_handle()) } == 0 { Err(Error::last_os_error()) } else { Ok(()) }
}
pub fn input_as_file() -> File {
    unsafe { File::from_raw_handle(GetStdHandle(INPUT)) }
}

pub fn on_its_own(command: &mut Command) -> &mut Command {
    const INPUT_OUTPUT_ERRORS: [u32; 3] = [INPUT, -11i32 as u32, -12i32 as u32];
    const IS_INHERITED: u32 = 1;
    INPUT_OUTPUT_ERRORS.iter().for_each(|s| _ = unsafe { SetHandleInformation(GetStdHandle(*s), IS_INHERITED, 0) });
    command.creation_flags(DETACHED | NEW_GROUP)
}
pub fn kill_group(child: &mut Child) {
    let _ = Command::new("taskkill").args(["/F", "/T", "/PID", &child.id().to_string()]).output();
    let _ = child.kill();
}

pub fn give_file(_: &File, _: i32) -> Result<()> {
    Err(Error::other("programs for Windows cannot be given a file by its number"))
}

pub fn path_from_bytes(bytes: Vec<u8>) -> PathBuf {
    PathBuf::from(OsString::from(String::from_utf8_lossy(&bytes).into_owned()))
}

pub fn memory_is_short() -> bool {
    let mut now = MemoryStatus { size: size_of::<MemoryStatus>() as u32, ..MemoryStatus::default() };
    unsafe { GlobalMemoryStatusEx(&mut now) != 0 && now.left < now.all / 8 }
}

pub struct Used {
    pub user: Duration,
    pub system: Duration,
    pub peak_kilobytes: i64,
}
pub fn wait_for_any() -> Option<(i32, i32)> {
    None
}
pub fn wait_and_measure(mut child: Child) -> std::result::Result<Used, String> {
    let status = child.wait().map_err(|e| format!("cannot wait for the program: {e}"))?;
    if !status.success() {
        return Err(format!("the program failed with exit status {}", status_of(status)));
    }
    let process = child.as_raw_handle();
    let (mut times, mut memory) = ([0u64; 4], Counters { size: size_of::<Counters>() as u32, ..Counters::default() });
    let [created, ended, system, user] = &mut times;
    unsafe {
        GetProcessTimes(process, created, ended, system, user);
        K32GetProcessMemoryInfo(process, &mut memory, size_of::<Counters>() as u32);
    }
    let time = |t: u64| Duration::from_nanos(t * 100);
    Ok(Used { user: time(times[3]), system: time(times[2]), peak_kilobytes: (memory.peak >> 10) as i64 })
}

pub fn go_on_apart(_: File, _: bool, _: impl FnOnce(File)) {}
