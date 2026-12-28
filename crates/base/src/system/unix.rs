use crate::located::Located;
use super::{ANONYMOUS, FIXED_IF_FREE, Facts, NORESERVE, POPULATE, WITHOUT_LINKS_OR_WAITING};
use std::ffi::{CStr, CString, OsString, c_char};
use std::fs::{DirBuilder, File, Metadata};
use std::io::{Error, ErrorKind, Result};
use std::os::fd::AsRawFd;
use std::os::unix::ffi::OsStringExt;
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::ptr::null_mut;

pub use std::os::unix::fs::FileExt as Positioned;

pub(crate) const MAPPED_IN: usize = super::PAGE;
pub(crate) const COMMITS: bool = false;
pub const FORKS: bool = true;
pub(crate) const FAULTS_IN_THE_LIBRARY: bool = true;
const READ: i32 = 1;
pub(crate) const READ_WRITE: i32 = 3;
const SHARED: i32 = 0x1;
const PRIVATE: i32 = 0x2;
const FIXED: i32 = 0x10;

unsafe extern "C" {
    static environ: *const *const c_char;
    #[link_name = "fork"]
    fn fork_process() -> i32;
    fn waitpid(process: i32, status: *mut i32, options: i32) -> i32;
    fn geteuid() -> u32;
    fn setpriority(which: i32, who: u32, priority: i32) -> i32;
    fn mmap(at: *mut u8, len: usize, protection: i32, flags: i32, file: i32, offset: i64) -> *mut u8;
    fn munmap(at: *mut u8, len: usize) -> i32;
    fn mprotect(at: *mut u8, len: usize, protection: i32) -> i32;
    fn execve(program: *const c_char, args: *const *const c_char, environment: *const *const c_char) -> i32;
    fn _exit(status: i32) -> !;
}

pub fn is_own(file: &File) -> bool {
    const OTHERS_WRITE: u32 = 0o022;
    file.metadata().is_ok_and(|m| m.uid() == unsafe { geteuid() } && m.mode() & OTHERS_WRITE == 0)
}
pub fn make_own_folder(path: &Path) -> Result<()> {
    DirBuilder::new().recursive(true).mode(0o700).create(path)?;
    let m = std::fs::metadata(path)?;
    if m.uid() == unsafe { geteuid() } { Ok(()) } else { Err(ErrorKind::PermissionDenied.into()) }
}
pub fn own_files() -> std::fs::OpenOptions {
    let mut o = File::options();
    o.mode(0o600);
    o
}
pub fn new_own_file(path: &Path) -> Result<File> {
    own_files().write(true).create(true).truncate(true).open(path)
}
pub fn lock_for_writers(file: &File) -> Result<()> {
    file.lock()
}

pub fn give_way() {
    const THIS_PROCESS: i32 = 0;
    const LEAST: i32 = 19;
    unsafe { setpriority(THIS_PROCESS, 0, LEAST) };
}

pub fn leave_at_once(status: i32) -> ! {
    unsafe { _exit(status) }
}

pub(crate) fn fork() -> i32 {
    unsafe { fork_process() }
}
pub(crate) fn wait_for(child: i32) {
    unsafe { waitpid(child, std::ptr::null_mut(), 0) };
}

pub(crate) fn map(at: usize, len: usize, file: Option<&File>) -> Result<()> {
    map_as(FIXED_IF_FREE, at, len, file)
}
pub(crate) fn map_over(at: usize, len: usize) -> Result<()> {
    map_as(FIXED, at, len, None)
}
fn map_as(fixed: i32, at: usize, len: usize, file: Option<&File>) -> Result<()> {
    let flags = PRIVATE | fixed | if file.is_some() { 0 } else { ANONYMOUS | NORESERVE };
    let got = unsafe { mmap(at as *mut u8, len, READ_WRITE, flags, file.map_or(-1, |f| f.as_raw_fd()), 0) };
    if got as usize == at {
        return Ok(());
    }
    if got as isize != -1 {
        unsafe { munmap(got, len) };
    }
    Err(Error::other("the address of the image is taken"))
}
pub(crate) fn commit(_: usize, _: usize) -> bool {
    true
}

pub(crate) fn map_shared(file: &File, len: usize, at_once: bool) -> Result<*const u8> {
    let start = unsafe { mmap(null_mut(), len, READ, SHARED | if at_once { POPULATE } else { 0 }, file.as_raw_fd(), 0) };
    if start as isize == -1 { Err(Error::last_os_error()) } else { Ok(start) }
}
pub(crate) unsafe fn unmap_shared(start: *const u8, len: usize) {
    unsafe { munmap(start.cast_mut(), len) };
}

pub(crate) fn on_a_stack(size: usize, work: &mut dyn FnMut()) -> bool {
    const GUARD: usize = 64 << 10;
    extern "C" fn run(work: *mut &mut dyn FnMut()) {
        unsafe { (*work)() }
    }
    let mut work = work;
    unsafe {
        let start = mmap(null_mut(), size + GUARD, READ_WRITE, PRIVATE | ANONYMOUS | NORESERVE, -1, 0);
        if start as isize == -1 {
            return false;
        }
        let is_guarded = mprotect(start, GUARD, 0) == 0;
        if is_guarded {
            call_on(&mut work, run, start.add(size + GUARD));
        }
        munmap(start, size + GUARD);
        is_guarded
    }
}

#[cfg(target_arch = "x86_64")]
#[unsafe(naked)]
unsafe extern "C" fn call_on(work: *mut &mut dyn FnMut(), run: extern "C" fn(*mut &mut dyn FnMut()), top: *mut u8) {
    std::arch::naked_asm!("push rbp", "mov rbp, rsp", "mov rsp, rdx", "call rsi", "mov rsp, rbp", "pop rbp", "ret")
}
#[cfg(target_arch = "aarch64")]
#[unsafe(naked)]
unsafe extern "C" fn call_on(work: *mut &mut dyn FnMut(), run: extern "C" fn(*mut &mut dyn FnMut()), top: *mut u8) {
    std::arch::naked_asm!("stp x29, x30, [sp, #-16]!", "mov x29, sp", "mov sp, x2", "blr x1", "mov sp, x29", "ldp x29, x30, [sp], #16", "ret")
}
#[cfg(target_arch = "riscv64")]
#[unsafe(naked)]
unsafe extern "C" fn call_on(work: *mut &mut dyn FnMut(), run: extern "C" fn(*mut &mut dyn FnMut()), top: *mut u8) {
    std::arch::naked_asm!("addi sp, sp, -16", "sd ra, 8(sp)", "sd s0, 0(sp)", "mv s0, sp", "mv sp, a2", "jalr a1", "mv sp, s0", "ld ra, 8(sp)", "ld s0, 0(sp)", "addi sp, sp, 16", "ret")
}

impl From<&Metadata> for Facts {
    fn from(m: &Metadata) -> Facts {
        Facts { is_file: m.is_file(), is_folder: m.is_dir(), device: m.dev(), inode: m.ino(), links: m.nlink(), size: m.size(), modified: (m.mtime(), m.mtime_nsec()), changed: (m.ctime(), m.ctime_nsec()) }
    }
}
impl Facts {
    pub fn of(path: &Path) -> Result<Facts> {
        std::fs::metadata(path.located()).map(|m| Facts::from(&m))
    }
    pub fn of_file(file: &File) -> Result<Facts> {
        file.metadata().map(|m| Facts::from(&m))
    }
}

pub fn open_plain(path: &Path) -> Result<File> {
    File::options().read(true).custom_flags(WITHOUT_LINKS_OR_WAITING).open(path.located())
}

pub struct Restart {
    program: CString,
    args: Vec<*const c_char>,
    environment: Vec<*const c_char>,
}
unsafe impl Sync for Restart {}

impl Restart {
    pub fn new(program: &Path, args: impl Iterator<Item = OsString>, told: &[(&str, String)]) -> Option<Restart> {
        let list = |all: &mut dyn Iterator<Item = Vec<u8>>| -> Option<Vec<*const c_char>> {
            let mut out: Vec<*const c_char> = all.map(|x| CString::new(x).ok().map(|x| x.into_raw().cast_const())).collect::<Option<_>>()?;
            out.push(null_mut());
            Some(out)
        };
        let args = list(&mut args.map(OsString::into_vec))?;
        let mut environment = list(&mut told.iter().map(|(name, value)| format!("{name}={value}").into_bytes()))?;
        environment.pop();
        let names_one_told = |v: &[u8]| told.iter().any(|(name, _)| v.strip_prefix(name.as_bytes()).is_some_and(|rest| rest.first() == Some(&b'=')));
        unsafe {
            let mut at = environ;
            while !at.is_null() && !(*at).is_null() {
                if !names_one_told(CStr::from_ptr(*at).to_bytes()) {
                    environment.push(*at);
                }
                at = at.add(1);
            }
        }
        environment.push(null_mut());
        Some(Restart { program: CString::new(program.as_os_str().to_owned().into_vec()).ok()?, args, environment })
    }
    pub fn now(&self) -> ! {
        unsafe {
            execve(self.program.as_ptr(), self.args.as_ptr(), self.environment.as_ptr());
            _exit(101)
        }
    }
}

pub fn folder_of_libraries() -> Option<std::path::PathBuf> {
    None
}

pub fn whole(path: &Path) -> Result<std::path::PathBuf> {
    path.located().canonicalize()
}
pub fn to_start(program: PathBuf) -> PathBuf {
    program
}
pub fn shown(path: &Path) -> &Path {
    path
}
