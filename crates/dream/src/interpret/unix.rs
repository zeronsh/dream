use std::ffi::OsStr;
use std::fs::{DirBuilder, DirEntry, File, FileType, Metadata, OpenOptions, Permissions};
use std::io::{Error, Read as _, Result};
#[cfg(target_os = "linux")]
use std::os::fd::AsRawFd;
use std::os::fd::{FromRawFd, IntoRawFd};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{DirBuilderExt, DirEntryExt, FileTypeExt, MetadataExt, OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};

pub use std::os::unix::fs::FileExt as Positioned;

unsafe extern "C" {
    fn close(fd: i32) -> i32;
    #[cfg(target_os = "macos")]
    fn pthread_fchdir_np(fd: i32) -> i32;
    #[cfg(target_os = "linux")]
    fn unshare(what: i32) -> i32;
    #[cfg(target_os = "linux")]
    fn fchdir(fd: i32) -> i32;
}

#[cfg(target_os = "macos")]
pub fn inside<R>(folder: i64, act: impl FnOnce() -> R) -> Option<R> {
    if (folder as i32) < 0 || unsafe { pthread_fchdir_np(folder as i32) } != 0 {
        return None;
    }
    let done = act();
    unsafe { pthread_fchdir_np(-1) };
    Some(done)
}
#[cfg(target_os = "linux")]
pub fn inside<R>(folder: i64, act: impl FnOnce() -> R) -> Option<R> {
    const THE_FOLDER_OF_A_THREAD: i32 = 0x200;
    const ONLY_ITS_PLACE: i32 = if cfg!(target_arch = "aarch64") { 0o10040000 } else { 0o10200000 };
    thread_local! {
        static BEFORE: Option<File> = OpenOptions::new().read(true).custom_flags(ONLY_ITS_PLACE).open(".").ok().filter(|_| unsafe { unshare(THE_FOLDER_OF_A_THREAD) } == 0);
    }
    if (folder as i32) < 0 {
        return None;
    }
    BEFORE.with(|before| {
        let before = before.as_ref()?.as_raw_fd();
        if unsafe { fchdir(folder as i32) } != 0 {
            return None;
        }
        let done = act();
        assert_eq!(unsafe { fchdir(before) }, 0, "the folder the program was started in is gone");
        Some(done)
    })
}
#[cfg(not(any(target_os = "macos", target_os = "linux")))]
pub fn inside<R>(_: i64, _: impl FnOnce() -> R) -> Option<R> {
    None
}

pub fn from_number(fd: i32) -> File {
    unsafe { File::from_raw_fd(fd) }
}
pub fn to_number(file: File) -> i64 {
    file.into_raw_fd() as i64
}
pub fn close_number(fd: i32) -> Result<()> {
    if unsafe { close(fd) } == 0 { Ok(()) } else { Err(Error::last_os_error()) }
}
pub fn path_of(bytes: &[u8]) -> PathBuf {
    OsStr::from_bytes(bytes).into()
}
pub fn options(mode: i64) -> OpenOptions {
    let mut options = OpenOptions::new();
    options.mode(mode as u32);
    options
}
pub fn make_folder(path: &Path, mode: i64) -> Result<()> {
    DirBuilder::new().mode(mode as u32).create(path)
}
pub fn permissions(_: Metadata, mode: i64) -> Permissions {
    Permissions::from_mode(mode as u32)
}
pub fn give_to(file: &File, owner: u32, group: u32) -> Result<()> {
    std::os::unix::fs::fchown(file, Some(owner), Some(group))
}
pub fn make_link(target: &Path, path: &Path) -> Result<()> {
    std::os::unix::fs::symlink(target, path)
}
pub fn random(into: &mut [u8]) -> Result<usize> {
    File::open("/dev/urandom").and_then(|mut f| f.read(into))
}
pub fn number_in(entry: &DirEntry) -> u64 {
    entry.ino()
}
pub fn special_kind(t: FileType) -> u8 {
    match () {
        _ if t.is_socket() => 12,
        _ if t.is_fifo() => 1,
        _ if t.is_char_device() => 2,
        _ => 6,
    }
}

pub fn description(path: &Path, through_links: bool) -> Result<[u64; 18]> {
    if through_links { path.metadata() } else { path.symlink_metadata() }.map(|m| words(&m))
}
pub fn description_of(file: &File) -> Result<[u64; 18]> {
    file.metadata().map(|m| words(&m))
}
fn words(m: &Metadata) -> [u64; 18] {
    let mode_and_user = m.mode() as u64 | (m.uid() as u64) << 32;
    let times = [m.atime(), m.atime_nsec(), m.mtime(), m.mtime_nsec(), m.ctime(), m.ctime_nsec()].map(|t| t as u64);
    let [a, b, c, d, e, f] = times;
    let size = if m.is_file() || m.is_dir() || m.is_symlink() { m.size() } else { 0 };
    [m.dev(), m.ino(), m.nlink(), mode_and_user, m.gid() as u64, m.rdev(), size, m.blksize(), m.blocks(), a, b, c, d, e, f, 0, 0, 0]
}
