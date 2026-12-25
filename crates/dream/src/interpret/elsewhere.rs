#[cfg_attr(unix, path = "unix.rs")]
#[cfg_attr(windows, path = "windows.rs")]
mod files;

use super::*;
use files::*;
use std::collections::BTreeMap;
use std::ffi::{CStr, OsStr};
use std::fs::{File, FileTimes, ReadDir};
use std::io::{Error, ErrorKind, Read as _, Result, Seek as _, SeekFrom, Write as _};
use std::iter::Peekable;
use std::mem::ManuallyDrop;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant, SystemTime};

const NOT_PERMITTED: i64 = -1;
const NOT_FOUND: i64 = -2;
const UNKNOWN_FAILURE: i64 = -5;
const BAD_FILE: i64 = -9;
const NOT_ALLOWED: i64 = -13;
const NOT_A_FOLDER: i64 = -20;
const IS_A_FOLDER: i64 = -21;
const INVALID: i64 = -22;
const TOO_LONG: i64 = -36;
const TOO_SMALL: i64 = -34;
const SAME_ON_EVERY_SYSTEM: i32 = 34;
const WALL: i64 = 0;
const RECENT_WALL: i64 = 5;
const HERE: i64 = -100;
const NOT_THROUGH_LINKS: i64 = 0x100;
const LEFT_AS_IT_IS: i64 = (1 << 30) - 2;
const REMOVES_A_FOLDER: i64 = 0x200;
const DAY: Duration = Duration::from_secs(86400);
const ENTRY_HEADER: usize = 19;

struct Folder {
    path: PathBuf,
    left: Option<Peekable<ReadDir>>,
}
static FOLDERS: Mutex<BTreeMap<i64, Folder>> = Mutex::new(BTreeMap::new());

fn on_linux(e: Error) -> i64 {
    match e.raw_os_error() {
        _ if cfg!(windows) => of_kind(e.kind()),
        Some(35) if cfg!(any(target_os = "macos", target_os = "freebsd")) => -11,
        Some(11) if cfg!(any(target_os = "macos", target_os = "freebsd")) => -35,
        Some(62) if cfg!(any(target_os = "macos", target_os = "freebsd")) => -40,
        Some(63) if cfg!(any(target_os = "macos", target_os = "freebsd")) => -36,
        Some(66) if cfg!(any(target_os = "macos", target_os = "freebsd")) => -39,
        Some(69) if cfg!(any(target_os = "macos", target_os = "freebsd")) => -122,
        Some(n) if n <= SAME_ON_EVERY_SYSTEM || cfg!(target_os = "linux") => -n as i64,
        _ => UNKNOWN_FAILURE,
    }
}

fn of_kind(kind: ErrorKind) -> i64 {
    match kind {
        ErrorKind::PermissionDenied => NOT_ALLOWED,
        ErrorKind::NotFound => NOT_FOUND,
        ErrorKind::AlreadyExists => -17,
        ErrorKind::NotADirectory => NOT_A_FOLDER,
        ErrorKind::IsADirectory => IS_A_FOLDER,
        ErrorKind::InvalidFilename => TOO_LONG,
        ErrorKind::InvalidInput => INVALID,
        ErrorKind::BrokenPipe => -32,
        ErrorKind::StorageFull => -28,
        ErrorKind::DirectoryNotEmpty => -39,
        _ => UNKNOWN_FAILURE,
    }
}

fn number(r: Result<u64>) -> i64 {
    r.map_or_else(on_linux, |n| n as i64)
}

fn with_file(fd: i64, act: impl FnOnce(&mut File) -> Result<u64>) -> i64 {
    if fd as i32 >= 0 { number(act(&mut ManuallyDrop::new(from_number(fd as i32)))) } else { BAD_FILE }
}

fn name_at(at: i64) -> PathBuf {
    path_of(unsafe { CStr::from_ptr(at as *const _) }.to_bytes())
}

fn path_at(folder: i64, at: i64) -> Option<PathBuf> {
    let name = name_at(at);
    if folder as i32 as i64 == HERE || name.is_absolute() {
        return Some(name);
    }
    Some(FOLDERS.lock().unwrap().get(&folder)?.path.join(name))
}

fn put<const N: usize>(at: i64, words: [u64; N]) -> u64 {
    unsafe { (at as *mut [u64; N]).write_unaligned(words) };
    0
}

fn open(path: PathBuf, whole: PathBuf, flags: i64, mode: i64) -> i64 {
    let has = |bit: i64| flags & bit != 0;
    if has(0o200000) && path.metadata().is_ok_and(|m| !m.is_dir()) {
        return NOT_A_FOLDER;
    }
    let writes = flags & 3 != 0;
    let mut options = files::options(mode);
    options.read(flags & 3 != 1).write(writes).append(writes && has(0o2000)).truncate(has(0o1000));
    options.create(has(0o100)).create_new(has(0o100) && has(0o200));
    if writes && path.is_dir() {
        return IS_A_FOLDER;
    }
    let opened = options.open(&path).and_then(|file| Ok((file.metadata()?.is_dir(), file)));
    match opened {
        Ok((is_folder, file)) => {
            let fd = to_number(file);
            if is_folder {
                FOLDERS.lock().unwrap().insert(fd, Folder { path: whole, left: None });
            }
            fd
        }
        Err(e) => on_linux(e),
    }
}

fn entries(fd: i64, into: i64, size: usize) -> i64 {
    let mut folders = FOLDERS.lock().unwrap();
    let Some(folder) = folders.get_mut(&fd) else { return NOT_A_FOLDER };
    let left = match &mut folder.left {
        Some(left) => left,
        none => match inside(fd, || Path::new(".").read_dir()).unwrap_or_else(|| folder.path.read_dir()) {
            Ok(all) => none.insert(all.peekable()),
            Err(e) => return on_linux(e),
        },
    };
    let mut bytes: Vec<u8> = vec![];
    let fits = |bytes: &Vec<u8>, name: &OsStr| bytes.len() + (ENTRY_HEADER + name.len() + 1).next_multiple_of(8) <= size;
    while let Some(entry) = left.next_if(|e| e.as_ref().map_or(true, |e| fits(&bytes, &e.file_name()))) {
        let Ok(entry) = entry else { continue };
        let name = entry.file_name();
        let kind = entry.file_type().map_or(0, |t| match () {
            _ if t.is_dir() => 4,
            _ if t.is_file() => 8,
            _ if t.is_symlink() => 10,
            _ => special_kind(t),
        });
        let length = (ENTRY_HEADER + name.len() + 1).next_multiple_of(8);
        let end = bytes.len() + length;
        bytes.extend([number_in(&entry).to_le_bytes(), (end as u64).to_le_bytes()].concat());
        bytes.extend((length as u16).to_le_bytes());
        bytes.push(kind);
        bytes.extend(name.as_encoded_bytes());
        bytes.resize(end, 0);
    }
    if bytes.is_empty() && left.peek().is_some() {
        return INVALID;
    }
    unsafe { std::ptr::copy_nonoverlapping(bytes.as_ptr(), into as *mut u8, bytes.len()) };
    bytes.len() as i64
}

fn clock(which: i64, into: i64) -> i64 {
    static START: OnceLock<Instant> = OnceLock::new();
    let steady = START.get_or_init(Instant::now).elapsed() + DAY;
    let now = if matches!(which, WALL | RECENT_WALL) { SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).unwrap_or_default() } else { steady };
    put(into, [now.as_secs(), now.subsec_nanos() as u64]) as i64
}

fn change_times(path: PathBuf, times: i64, how: i64) -> i64 {
    if how & NOT_THROUGH_LINKS != 0 && path.symlink_metadata().is_ok_and(|m| m.is_symlink()) {
        return NOT_OFFERED;
    }
    let [read, read_nanos, changed, changed_nanos] = unsafe { (times as *const [i64; 4]).read_unaligned() };
    let time = |seconds: i64, nanos: i64| match seconds {
        0.. => SystemTime::UNIX_EPOCH + Duration::new(seconds as u64, nanos as u32),
        _ => SystemTime::UNIX_EPOCH - Duration::from_secs(seconds.unsigned_abs()) + Duration::from_nanos(nanos as u64),
    };
    let mut wanted = FileTimes::new();
    if read_nanos != LEFT_AS_IT_IS {
        wanted = wanted.set_accessed(time(read, read_nanos));
    }
    if changed_nanos != LEFT_AS_IT_IS {
        wanted = wanted.set_modified(time(changed, changed_nanos));
    }
    number(File::open(path).and_then(|f| f.set_times(wanted)).map(|()| 0))
}

pub fn really(n: i64, given: &[i64]) -> i64 {
    let mut all = [0; 4];
    all.iter_mut().zip(given).for_each(|(a, b)| *a = *b);
    let [a, b, c, d] = all;
    let filled = |at: i64, len: i64| unsafe { std::slice::from_raw_parts_mut(at as *mut u8, len as usize) };
    let there = |folder: i64, at: i64, act: &dyn Fn(PathBuf) -> i64| {
        let Some(path) = path_at(folder, at) else { return BAD_FILE };
        match inside(folder, || act(name_at(at))).unwrap_or_else(|| act(path.clone())) {
            NOT_FOUND if cfg!(windows) && path.ancestors().skip(1).any(Path::is_file) => NOT_A_FOLDER,
            r => r,
        }
    };
    match n {
        READ | PREAD if FOLDERS.lock().unwrap().contains_key(&a) => IS_A_FOLDER,
        READ => with_file(a, |f| Ok(f.read(filled(b, c))? as u64)),
        PREAD => with_file(a, |f| Ok(f.read_at(filled(b, c), d as u64)? as u64)),
        WRITE => with_file(a, |f| Ok(f.write(filled(b, c))? as u64)),
        PWRITE => with_file(a, |f| Ok(f.write_at(filled(b, c), d as u64)? as u64)),
        SEEK => match c {
            0 if b < 0 => INVALID,
            0 => with_file(a, |f| f.seek(SeekFrom::Start(b as u64))),
            1 => with_file(a, |f| f.seek(SeekFrom::Current(b))),
            2 => with_file(a, |f| f.seek(SeekFrom::End(b))),
            _ => INVALID,
        },
        FSYNC | FDATASYNC if cfg!(windows) && FOLDERS.lock().unwrap().contains_key(&a) => 0,
        FSYNC | FDATASYNC => with_file(a, |f| f.sync_all().map(|()| 0)),
        FTRUNCATE => with_file(a, |f| f.set_len(b as u64).map(|()| 0)),
        FALLOCATE if b == 0 => with_file(a, |f| {
            let end = c as u64 + d as u64;
            if f.metadata()?.len() < end {
                f.set_len(end)?;
            }
            Ok(0)
        }),
        FSTAT => with_file(a, |f| description_of(f).map(|d| put(b, d))),
        CLOSE => {
            FOLDERS.lock().unwrap().remove(&a);
            number(close_number(a as i32).map(|()| 0))
        }
        OPENAT => there(a, b, &|p| open(p, path_at(a, b).unwrap_or_default(), c, d)),
        NEWFSTATAT => there(a, b, &|p| number(description(&p, d & NOT_THROUGH_LINKS == 0).map(|d| put(c, d)))),
        UNLINK => there(HERE, a, &|p| match number(std::fs::remove_file(&p).map(|()| 0)) {
            NOT_PERMITTED | NOT_ALLOWED if p.symlink_metadata().is_ok_and(|m| m.is_dir()) => IS_A_FOLDER,
            r => r,
        }),
        UNLINKAT => there(a, b, &|p| number(if c & REMOVES_A_FOLDER != 0 { std::fs::remove_dir(p) } else { std::fs::remove_file(p) }.map(|()| 0))),
        FCHMOD => with_file(a, |f| f.set_permissions(permissions(f.metadata()?, b)).map(|()| 0)),
        FCHOWN => with_file(a, |f| give_to(f, b as u32, c as u32).map(|()| 0)),
        SYMLINKAT => {
            let target = path_of(unsafe { CStr::from_ptr(a as *const _) }.to_bytes());
            there(b, c, &|p| number(make_link(&target, &p).map(|()| 0)))
        }
        READLINKAT => there(a, b, &|p| {
            number(p.read_link().map(|target| {
                let name = target.as_os_str().as_encoded_bytes();
                let size = name.len().min(d as usize);
                filled(c, d)[..size].copy_from_slice(&name[..size]);
                size as u64
            }))
        }),
        LINK => there(HERE, a, &|from| there(HERE, b, &|to| number(std::fs::hard_link(&from, to).map(|()| 0)))),
        FCHMODAT => there(a, b, &|p| number(p.metadata().and_then(|m| std::fs::set_permissions(&p, permissions(m, c))).map(|()| 0))),
        UTIMENSAT => there(a, b, &|p| change_times(p, c, d)),
        MKDIR => there(HERE, a, &|p| number(make_folder(&p, b).map(|()| 0))),
        RMDIR => there(HERE, a, &|p| number(std::fs::remove_dir(p).map(|()| 0))),
        RENAME => there(HERE, a, &|from| {
            there(HERE, b, &|to| match (from.is_dir(), to.is_dir()) {
                (false, true) if from.exists() => IS_A_FOLDER,
                (true, false) if to.exists() => NOT_A_FOLDER,
                _ => number(std::fs::rename(&from, to).map(|()| 0)),
            })
        }),
        GETDENTS => entries(a, b, c as usize),
        GETCWD => {
            let Ok(here) = std::env::current_dir() else { return NOT_FOUND };
            let name = [here.as_os_str().as_encoded_bytes(), &[0]].concat();
            if name.len() > b as usize {
                return TOO_SMALL;
            }
            filled(a, b)[..name.len()].copy_from_slice(&name);
            name.len() as i64
        }
        GETPID => std::process::id() as i64,
        GETRANDOM => number(random(filled(a, b)).map(|n| n as u64)),
        CLOCK_GETTIME => clock(a, b),
        NANOSLEEP => {
            let [seconds, nanos] = unsafe { (a as *const [u64; 2]).read_unaligned() };
            std::thread::sleep(Duration::from_secs(seconds) + Duration::from_nanos(nanos));
            0
        }
        _ => NOT_OFFERED,
    }
}
