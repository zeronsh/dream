use std::ffi::{CString, OsStr, c_char};
use std::fs::{DirBuilder, DirEntry, File, FileType, Metadata, OpenOptions, Permissions};
use std::io::{Error, ErrorKind, Read as _, Result};
use std::os::fd::AsRawFd;
use std::os::fd::{FromRawFd, IntoRawFd};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{DirBuilderExt, DirEntryExt, FileTypeExt, MetadataExt, OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};

pub use std::os::unix::fs::FileExt as Positioned;

const ON_BSD: bool = cfg!(any(target_os = "macos", target_os = "freebsd"));
#[cfg(target_os = "macos")]
const PAST_THE_LAST: i32 = 6;
#[cfg(target_os = "macos")]
const IS_PACKED: u32 = 0x20;
#[cfg(target_os = "macos")]
const NO_SUCH_ATTRIBUTE: i32 = 93;
const MOST_OF_A_VOLUME: usize = 293;
const TOLD_OF_A_VOLUME: usize = 15;

unsafe extern "C" {
    fn close(fd: i32) -> i32;
    fn lseek(fd: i32, from: i64, to: i32) -> i64;
    fn fcntl(fd: i32, what: i32, ...) -> i32;
    fn getrlimit(what: i32, into: *mut [u64; 2]) -> i32;
    fn setrlimit(what: i32, wanted: *const [u64; 2]) -> i32;
    fn utimensat(folder: i32, path: *const c_char, times: *const [i64; 4], how: i32) -> i32;
    #[cfg_attr(all(target_os = "macos", target_arch = "x86_64"), link_name = "statfs$INODE64")]
    fn statfs(path: *const c_char, into: *mut [u64; MOST_OF_A_VOLUME]) -> i32;
    #[cfg(target_os = "macos")]
    fn renamex_np(from: *const c_char, to: *const c_char, how: u32) -> i32;
    #[cfg(not(target_os = "freebsd"))]
    fn getxattr(path: *const c_char, name: *const c_char, into: *mut std::ffi::c_void, size: usize, from: u64, how: i32) -> isize;
    #[cfg(not(target_os = "freebsd"))]
    fn listxattr(path: *const c_char, into: *mut std::ffi::c_void, size: usize, how: i32) -> isize;
    #[cfg(not(target_os = "freebsd"))]
    fn setxattr(path: *const c_char, name: *const c_char, value: *const std::ffi::c_void, size: usize, from: u64, how: i32) -> i32;
    #[cfg(not(target_os = "freebsd"))]
    fn removexattr(path: *const c_char, name: *const c_char, how: i32) -> i32;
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

fn done(r: i64) -> Result<u64> {
    if r < 0 { Err(Error::last_os_error()) } else { Ok(r as u64) }
}
fn with_zero(path: &Path) -> Result<CString> {
    Ok(CString::new(path.as_os_str().as_bytes())?)
}

pub fn control(file: &File, what: i64, value: i64) -> Result<u64> {
    const APPENDS: [i64; 2] = [0o2000, if ON_BSD { 8 } else { 0o2000 }];
    const NEVER_WAITS: [i64; 2] = [0o4000, if ON_BSD { 4 } else { 0o4000 }];
    const HOW_IT_IS_OPENED: i64 = 3;
    let told = |from: usize, flags: i64| [APPENDS, NEVER_WAITS].iter().filter(|f| flags & f[from] != 0).map(|f| f[1 - from]).sum::<i64>();
    let ask = |what: i64, value: i64| done(unsafe { fcntl(file.as_raw_fd(), what as i32, value as i32) } as i64);
    match what {
        1 | 2 => ask(what, value),
        3 => ask(3, 0).map(|flags| flags & HOW_IT_IS_OPENED as u64 | told(1, flags as i64) as u64),
        4 => ask(4, told(0, value)),
        1030 if cfg!(target_os = "macos") => ask(67, value),
        1030 if cfg!(target_os = "freebsd") => ask(17, value),
        1030 => ask(what, value),
        _ => Err(ErrorKind::InvalidInput.into()),
    }
}

pub fn next_part(file: &File, from: i64, of_data: bool) -> Result<u64> {
    let to = if of_data == cfg!(target_os = "macos") { 4 } else { 3 };
    let found = done(unsafe { lseek(file.as_raw_fd(), from, to) });
    #[cfg(target_os = "macos")]
    if found.as_ref().is_err_and(|e| e.raw_os_error() == Some(PAST_THE_LAST)) {
        let facts = file.metadata()?;
        if std::os::macos::fs::MetadataExt::st_flags(&facts) & IS_PACKED != 0 && (from as u64) < facts.len() {
            return Ok(if of_data { from as u64 } else { facts.len() });
        }
    }
    found
}

#[cfg(target_os = "macos")]
pub fn path_of_open(fd: i32) -> Result<PathBuf> {
    const TELLS_THE_PATH: i32 = 50;
    let mut name = [0u8; 1024];
    done(unsafe { fcntl(fd, TELLS_THE_PATH, name.as_mut_ptr()) } as i64)?;
    Ok(path_of(name.split(|b| *b == 0).next().unwrap_or_default()))
}
#[cfg(target_os = "linux")]
pub fn path_of_open(fd: i32) -> Result<PathBuf> {
    Path::new(&format!("/proc/self/fd/{fd}")).read_link()
}
#[cfg(target_os = "freebsd")]
pub fn path_of_open(_: i32) -> Result<PathBuf> {
    Err(ErrorKind::Unsupported.into())
}

pub fn limit_of_files(wanted: i64, before: i64) -> Result<u64> {
    const OF_FILES: i32 = if ON_BSD { 8 } else { 7 };
    const WITHOUT_END: u64 = if ON_BSD { i64::MAX as u64 } else { u64::MAX };
    let mut now = [0; 2];
    done(unsafe { getrlimit(OF_FILES, &mut now) } as i64)?;
    if wanted != 0 {
        let wanted = unsafe { (wanted as *const [u64; 2]).read_unaligned() }.map(|n| n.min(WITHOUT_END));
        done(unsafe { setrlimit(OF_FILES, &wanted) } as i64)?;
    }
    if before != 0 {
        unsafe { (before as *mut [u64; 2]).write_unaligned(now.map(|n| if n == WITHOUT_END { u64::MAX } else { n })) };
    }
    Ok(0)
}

#[cfg(target_os = "macos")]
pub fn give_back(file: &File, from: u64, len: u64) -> Result<u64> {
    const MAKES_A_HOLE: i32 = 99;
    done(unsafe { fcntl(file.as_raw_fd(), MAKES_A_HOLE, &[0, from, len] as *const [u64; 3]) } as i64)
}
#[cfg(not(target_os = "macos"))]
pub fn give_back(_: &File, _: u64, _: u64) -> Result<u64> {
    Err(ErrorKind::Unsupported.into())
}

pub fn times_of_link(path: &Path, times: [i64; 4]) -> Result<u64> {
    const HERE: i32 = if cfg!(target_os = "macos") { -2 } else { -100 };
    const OF_THE_LINK: i32 = if cfg!(target_os = "macos") { 0x20 } else if ON_BSD { 0x200 } else { 0x100 };
    const NOW: i64 = (1 << 30) - 1;
    const AS_IT_IS: i64 = (1 << 30) - 2;
    let times = times.map(|t| match t {
        NOW if ON_BSD => -1,
        AS_IT_IS if ON_BSD => -2,
        t => t,
    });
    done(unsafe { utimensat(HERE, with_zero(path)?.as_ptr(), &times, OF_THE_LINK) } as i64)
}

pub fn give_place_to(path: &Path, owner: u32, group: u32, through_links: bool) -> Result<()> {
    let give = if through_links { std::os::unix::fs::chown } else { std::os::unix::fs::lchown };
    give(path, Some(owner), Some(group))
}

#[cfg(target_os = "macos")]
pub fn rename_if_free(from: &Path, to: &Path) -> Result<u64> {
    const ONLY_IF_FREE: u32 = 4;
    done(unsafe { renamex_np(with_zero(from)?.as_ptr(), with_zero(to)?.as_ptr(), ONLY_IF_FREE) } as i64)
}
#[cfg(not(target_os = "macos"))]
pub fn rename_if_free(_: &Path, _: &Path) -> Result<u64> {
    Err(ErrorKind::Unsupported.into())
}

pub fn space_at(path: &Path) -> Result<[u64; TOLD_OF_A_VOLUME]> {
    let mut all = [0; MOST_OF_A_VOLUME];
    done(unsafe { statfs(with_zero(path)?.as_ptr(), &mut all) } as i64)?;
    let mut told = [0; TOLD_OF_A_VOLUME];
    if ON_BSD {
        let block = if cfg!(target_os = "macos") { all[0] & u32::MAX as u64 } else { all[2] };
        let counts = if cfg!(target_os = "macos") { &all[1..6] } else { &all[4..9] };
        (told[1], told[9]) = (block, block);
        told[2..7].copy_from_slice(counts);
    } else {
        told.copy_from_slice(&all[..TOLD_OF_A_VOLUME]);
    }
    Ok(told)
}

#[cfg(not(target_os = "freebsd"))]
pub fn about_attributes(call: i64, given: [i64; 5]) -> Result<u64> {
    let [path, a, b, size, how] = given;
    #[cfg(target_os = "macos")]
    if call != super::LIST_ATTRIBUTES && unsafe { std::ffi::CStr::from_ptr(a as _) }.to_bytes().starts_with(b"system.") {
        return Err(if call == super::SET_ATTRIBUTE { ErrorKind::Unsupported.into() } else { Error::from_raw_os_error(NO_SUCH_ATTRIBUTE) });
    }
    let (from, how) = if cfg!(target_os = "macos") { (0, how << 1) } else { (how as u64, 0) };
    done(unsafe {
        match call {
            super::GET_ATTRIBUTE => getxattr(path as _, a as _, b as _, size as usize, 0, 0) as i64,
            super::LIST_ATTRIBUTES => listxattr(path as _, a as _, b as usize, 0) as i64,
            super::SET_ATTRIBUTE => setxattr(path as _, a as _, b as _, size as usize, from, how as i32) as i64,
            _ => removexattr(path as _, a as _, 0) as i64,
        }
    })
}
#[cfg(target_os = "freebsd")]
pub fn about_attributes(_: i64, _: [i64; 5]) -> Result<u64> {
    Err(ErrorKind::Unsupported.into())
}
