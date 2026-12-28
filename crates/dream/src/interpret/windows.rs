use dream_base::system::Facts;
use std::ffi::c_void;
use std::fs::{DirEntry, File, FileType, Metadata, OpenOptions, Permissions};
use std::io::{Error, ErrorKind, Result};
use std::os::windows::fs::{OpenOptionsExt, symlink_dir, symlink_file};
use std::os::windows::io::{FromRawHandle, IntoRawHandle};
use std::path::{Path, PathBuf};

pub use dream_base::system::Positioned;

type Handle = *mut c_void;
const FOLDERS_TOO: u32 = 0x0200_0000;
const THE_LINK_ITSELF: u32 = 0x0020_0000;
const ONLY_FACTS: u32 = 0x80;

#[link(name = "kernel32")]
unsafe extern "system" {
    fn GetStdHandle(which: u32) -> Handle;
    fn CloseHandle(handle: Handle) -> i32;
}
#[link(name = "bcryptprimitives", kind = "raw-dylib")]
unsafe extern "system" {
    fn ProcessPrng(into: *mut u8, len: usize) -> i32;
}

pub fn from_number(fd: i32) -> File {
    const FIRST_STREAM: u32 = -10i32 as u32;
    let handle = if fd <= 2 { unsafe { GetStdHandle(FIRST_STREAM - fd as u32) } } else { fd as usize as Handle };
    unsafe { File::from_raw_handle(handle) }
}
pub fn to_number(file: File) -> i64 {
    file.into_raw_handle() as i64
}
pub fn close_number(fd: i32) -> Result<()> {
    if fd <= 2 || unsafe { CloseHandle(fd as usize as Handle) } != 0 { Ok(()) } else { Err(Error::last_os_error()) }
}
pub fn path_of(bytes: &[u8]) -> PathBuf {
    crate::process::path_from_bytes(bytes.to_vec())
}
pub fn options(_: i64) -> OpenOptions {
    let mut options = OpenOptions::new();
    options.custom_flags(FOLDERS_TOO);
    options
}
pub fn make_folder(path: &Path, _: i64) -> Result<()> {
    std::fs::create_dir(path)
}
pub fn permissions(before: Metadata, mode: i64) -> Permissions {
    const MAY_BE_WRITTEN: i64 = 0o200;
    let mut now = before.permissions();
    now.set_readonly(mode & MAY_BE_WRITTEN == 0);
    now
}
pub fn give_to(_: &File, _: u32, _: u32) -> Result<()> {
    Ok(())
}
pub fn make_link(target: &Path, path: &Path) -> Result<()> {
    let folder = path.parent().unwrap_or(Path::new("."));
    if folder.join(target).is_dir() { symlink_dir(target, path) } else { symlink_file(target, path) }
}
pub fn random(into: &mut [u8]) -> Result<usize> {
    unsafe { ProcessPrng(into.as_mut_ptr(), into.len()) };
    Ok(into.len())
}
pub fn inside<R>(_: i64, _: impl FnOnce() -> R) -> Option<R> {
    None
}
pub fn number_in(_: &DirEntry) -> u64 {
    1
}
pub fn special_kind(_: FileType) -> u8 {
    6
}

pub fn description(path: &Path, through_links: bool) -> Result<[u64; 18]> {
    let is_link = !through_links && path.symlink_metadata()?.is_symlink();
    let flags = FOLDERS_TOO | if through_links { 0 } else { THE_LINK_ITSELF };
    let file = File::options().access_mode(ONLY_FACTS).custom_flags(flags).open(path)?;
    words(&file, is_link)
}
pub fn description_of(file: &File) -> Result<[u64; 18]> {
    words(file, false)
}
fn words(file: &File, is_link: bool) -> Result<[u64; 18]> {
    const LINK: u64 = 0o120777;
    const FOLDER: u64 = 0o040755;
    const PLAIN: u64 = 0o100644;
    const STREAM: u64 = 0o020600;
    const BLOCK: u64 = 4096;
    let Ok(f) = Facts::of_file(file) else { return Ok([0, 0, 1, STREAM, 0, 0, 0, BLOCK, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) };
    let mode = if is_link { LINK } else if f.is_folder { FOLDER } else { PLAIN };
    let [a, b, c, d] = [f.modified.0, f.modified.1, f.changed.0, f.changed.1].map(|t| t as u64);
    Ok([f.device, f.inode, f.links, mode, 0, 0, f.size, BLOCK, f.size.div_ceil(512), a, b, a, b, c, d, 0, 0, 0])
}

pub fn control(_: &File, what: i64, _: i64) -> Result<u64> {
    const READ_AND_WRITTEN: u64 = 2;
    match what {
        1 | 2 | 4 => Ok(0),
        3 => Ok(READ_AND_WRITTEN),
        _ => Err(ErrorKind::Unsupported.into()),
    }
}
pub fn next_part(_: &File, _: i64, _: bool) -> Result<u64> {
    Err(ErrorKind::InvalidInput.into())
}
pub fn path_of_open(_: i32) -> Result<PathBuf> {
    Err(ErrorKind::Unsupported.into())
}
pub fn limit_of_files(_: i64, _: i64) -> Result<u64> {
    Err(ErrorKind::Unsupported.into())
}
pub fn give_back(_: &File, _: u64, _: u64) -> Result<u64> {
    Err(ErrorKind::Unsupported.into())
}
pub fn times_of_link(_: &Path, _: [i64; 4]) -> Result<u64> {
    Err(ErrorKind::Unsupported.into())
}
pub fn give_place_to(_: &Path, _: u32, _: u32, _: bool) -> Result<()> {
    Ok(())
}
pub fn rename_if_free(_: &Path, _: &Path) -> Result<u64> {
    Err(ErrorKind::Unsupported.into())
}
pub fn space_at(_: &Path) -> Result<[u64; 15]> {
    Err(ErrorKind::Unsupported.into())
}
pub fn about_attributes(_: i64, _: [i64; 5]) -> Result<u64> {
    Err(ErrorKind::Unsupported.into())
}
