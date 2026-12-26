use dream_base::Mapping;
use dream_base::system::{Facts, Positioned};
use system::{A_REMOVED_FILE_STAYS_WHILE_IT_IS_OPEN, A_RUNNING_PROGRAM_CAN_BE_REPLACED, RUNNING_PROGRAMS_KEEP_THEIR_FILE, create_program, has_one_name, is_runnable, is_running, make_way};
use dream_base::par::par_for;
use std::ffi::{OsStr, OsString};
use std::fs::{File, OpenOptions, TryLockError};
use std::io::{Error, ErrorKind, Result, Write};
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};
use std::time::{Duration, Instant};

const COMPARED_BLOCK: usize = 64 << 10;
const MODULE: &[u8] = b"\0asm";
const LOOKS_AGAIN: Duration = Duration::from_millis(1);
const LONGEST_PAUSE: Duration = Duration::from_millis(16);
const GONE_WITHIN: Duration = Duration::from_secs(1);

#[derive(Clone, Copy, PartialEq, Eq)]
enum Taken {
    IsLeft,
    IsReplaced,
}

pub fn write_executable(path: &Path, image: &[u8]) -> Result<Facts> {
    when_free(|| write(path, image, Taken::IsReplaced, true))
}

pub fn write_library(path: &Path, image: &[u8]) -> Result<Facts> {
    match std::fs::symlink_metadata(path) {
        Ok(m) if !m.is_file() => write_executable(path, image),
        _ => replace(path, image),
    }
}

pub fn write_text(path: &Path, text: &[u8]) -> Result<Facts> {
    let in_place = || std::fs::write(path, text).and_then(|()| Facts::of(path));
    if std::fs::symlink_metadata(path).is_ok_and(|m| !m.is_file()) {
        return in_place();
    }
    match replace_by(path, text, |new| OpenOptions::new().read(true).write(true).create_new(true).open(new)) {
        Err(e) if e.kind() == ErrorKind::PermissionDenied => in_place(),
        written => written,
    }
}

pub fn write_unless_taken(path: &Path, image: &[u8]) -> Result<Option<Facts>> {
    write(path, image, Taken::IsLeft, !image.starts_with(MODULE))
}

pub fn remove_unless_taken(path: &Path) -> Result<bool> {
    let file = match open(path) {
        Ok(file) => file,
        Err(e) if is_running(&e) => return Ok(false),
        Err(e) => return Err(e),
    };
    if matches!(file.try_lock(), Err(TryLockError::WouldBlock)) {
        return Ok(false);
    }
    if leads_to(path, &file) {
        std::fs::remove_file(path)?;
    }
    Ok(true)
}

fn when_free<T>(mut run: impl FnMut() -> Result<Option<T>>) -> Result<T> {
    let mut pause = LOOKS_AGAIN;
    loop {
        if let Some(done) = run()? {
            return Ok(done);
        }
        std::thread::sleep(pause);
        pause = LONGEST_PAUSE.min(pause * 2);
    }
}

fn write(path: &Path, image: &[u8], taken: Taken, in_place: bool) -> Result<Option<Facts>> {
    let mut denied = None;
    let mut is_leaving = |e: &Error| {
        let waits = A_REMOVED_FILE_STAYS_WHILE_IT_IS_OPEN && (e.kind() == ErrorKind::PermissionDenied || is_running(e)) && denied.get_or_insert_with(Instant::now).elapsed() < GONE_WITHIN;
        if waits {
            std::thread::sleep(LOOKS_AGAIN);
        }
        waits
    };
    loop {
        let found = std::fs::symlink_metadata(path);
        let mut held = None;
        if let Some(meta) = found.as_ref().ok().filter(|m| m.is_file()) {
            let opened = open(path);
            if taken == Taken::IsLeft && opened.as_ref().is_err_and(is_running) {
                return Ok(None);
            }
            if opened.as_ref().is_err_and(|e| !is_running(e) && !meta.permissions().readonly() && is_leaving(e)) {
                continue;
            }
            let is_ours = opened.is_ok() && is_runnable(meta);
            if let Some(file) = opened.or_else(|_| File::open(path)).ok() {
                match file.try_lock() {
                    Err(TryLockError::WouldBlock) => return Ok(None),
                    Err(TryLockError::Error(e)) if is_ours => return Err(e),
                    _ if !leads_to(path, &file) => continue,
                    _ => {}
                }
                if is_ours && has_one_name(&file) {
                    if RUNNING_PROGRAMS_KEEP_THEIR_FILE && in_place {
                        return rewrite(&file, image).map(Some);
                    }
                    if is_same(&file, image)? {
                        return finish(&file).map(Some);
                    }
                }
                held = Some(file);
            }
        }
        let is_nothing = found.as_ref().is_err_and(|e| e.kind() == ErrorKind::NotFound);
        if !is_nothing && found.as_ref().map_or_else(|_| is_device(path), |m| !m.is_file() && !m.is_symlink()) {
            OpenOptions::new().write(true).open(path)?.write_all(image)?;
            return Facts::of(path).map(Some);
        }
        match found {
            Ok(_) if A_RUNNING_PROGRAM_CAN_BE_REPLACED => return replace(path, image).map(Some),
            Ok(_) => {
                let made = make_way(path);
                drop(held);
                match made {
                    Err(e) if is_leaving(&e) => continue,
                    Err(e) if e.kind() != ErrorKind::NotFound => return Err(e),
                    _ => {}
                }
            }
            Err(e) if e.kind() == ErrorKind::NotFound => {}
            Err(e) if is_leaving(&e) => continue,
            Err(e) => return Err(e),
        }
        match create_program(path) {
            Err(e) if e.kind() == ErrorKind::AlreadyExists || is_leaving(&e) => {}
            file => drop(file?),
        }
    }
}

fn open(path: &Path) -> Result<File> {
    OpenOptions::new().read(true).write(RUNNING_PROGRAMS_KEEP_THEIR_FILE).open(path)
}

fn leads_to(path: &Path, file: &File) -> bool {
    let place = |f: Facts| (f.device, f.inode);
    Facts::of(path).map(place).ok() == Facts::of_file(file).map(place).ok()
}

fn is_device(path: &Path) -> bool {
    Facts::of(path).is_ok_and(|f| !f.is_file && !f.is_folder)
}

fn beginning_of_new(path: &Path) -> Result<OsString> {
    let mut name = OsString::from(".");
    name.push(path.file_name().ok_or(ErrorKind::InvalidInput)?);
    name.push(".");
    Ok(name)
}

pub fn is_left_over(entry: &OsStr, path: &Path) -> bool {
    let Ok(beginning) = beginning_of_new(path) else { return false };
    let rest = entry.as_encoded_bytes().strip_prefix(beginning.as_encoded_bytes());
    rest.is_some_and(|r| r.first().is_some_and(u8::is_ascii_digit) && r.contains(&b'.') && r.iter().all(|b| b.is_ascii_digit() || *b == b'.'))
}

fn replace(path: &Path, image: &[u8]) -> Result<Facts> {
    replace_by(path, image, create_program)
}

fn replace_by(path: &Path, image: &[u8], create: impl Fn(&Path) -> Result<File>) -> Result<Facts> {
    static NEXT: AtomicU32 = AtomicU32::new(0);
    loop {
        let mut name = beginning_of_new(path)?;
        name.push(format!("{}.{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
        let new = path.with_file_name(name);
        let mut file = match create(&new) {
            Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
            file => file?,
        };
        if file.try_lock().is_ok() && !leads_to(&new, &file) {
            continue;
        }
        let written = file.write_all(image).and_then(|()| std::fs::rename(&new, path)).and_then(|()| Facts::of_file(&file));
        if written.is_err() {
            std::fs::remove_file(&new).ok();
        }
        return written;
    }
}

fn is_same(file: &File, image: &[u8]) -> Result<bool> {
    Ok(file.metadata()?.len() == image.len() as u64 && Mapping::lazy(file, image.len())?[..] == *image)
}

fn finish(file: &File) -> Result<Facts> {
    file.set_modified(std::time::SystemTime::now())?;
    Facts::of_file(file)
}

fn rewrite(file: &File, image: &[u8]) -> Result<Facts> {
    let old_len = file.metadata()?.len();
    let common = (old_len as usize).min(image.len());
    {
        let old = Mapping::lazy(file, common)?;
        let failed = AtomicBool::new(false);
        par_for(common.div_ceil(COMPARED_BLOCK), 8, |i| {
            let at = i * COMPARED_BLOCK;
            let end = (at + COMPARED_BLOCK).min(common);
            if old[at..end] != image[at..end] && file.write_all_at(&image[at..end], at as u64).is_err() {
                failed.store(true, Ordering::Relaxed);
            }
        });
        if failed.into_inner() {
            file.write_all_at(&image[..common], 0)?;
        }
    }
    file.write_all_at(&image[common..], common as u64)?;
    if old_len > image.len() as u64 {
        file.set_len(image.len() as u64)?;
    }
    finish(file)
}

#[cfg(unix)]
mod system {
    use std::fs::{File, Metadata};
    use std::io::{Error, ErrorKind, Result};
    use std::os::unix::fs::{MetadataExt, OpenOptionsExt, PermissionsExt};
    use std::path::Path;

    pub const RUNNING_PROGRAMS_KEEP_THEIR_FILE: bool = cfg!(any(target_os = "linux", target_os = "freebsd"));
    pub const A_RUNNING_PROGRAM_CAN_BE_REPLACED: bool = true;
    pub const A_REMOVED_FILE_STAYS_WHILE_IT_IS_OPEN: bool = false;

    pub fn create_program(path: &Path) -> Result<File> {
        File::options().read(true).write(true).create_new(true).mode(0o755).open(path)
    }
    pub fn is_runnable(m: &Metadata) -> bool {
        m.nlink() == 1 && m.permissions().mode() & 0o100 != 0
    }
    pub fn has_one_name(_: &File) -> bool {
        true
    }
    pub fn is_running(e: &Error) -> bool {
        e.kind() == ErrorKind::ExecutableFileBusy
    }
    pub fn make_way(path: &Path) -> Result<()> {
        std::fs::remove_file(path)
    }
}

#[cfg(windows)]
mod system {
    use dream_base::system::Facts;
    use std::fs::{File, Metadata};
    use std::io::{Error, ErrorKind, Result};
    use std::path::Path;

    pub const RUNNING_PROGRAMS_KEEP_THEIR_FILE: bool = true;
    pub const A_RUNNING_PROGRAM_CAN_BE_REPLACED: bool = false;
    pub const A_REMOVED_FILE_STAYS_WHILE_IT_IS_OPEN: bool = true;
    const REPLACED: &str = "replaced";
    const MOST_REPLACED: usize = 32;

    pub fn create_program(path: &Path) -> Result<File> {
        File::options().read(true).write(true).create_new(true).open(path)
    }
    pub fn is_runnable(_: &Metadata) -> bool {
        true
    }
    pub fn has_one_name(file: &File) -> bool {
        Facts::of_file(file).is_ok_and(|f| f.links == 1)
    }
    pub fn is_running(e: &Error) -> bool {
        const IN_USE: i32 = 32;
        e.raw_os_error() == Some(IN_USE)
    }
    pub fn make_way(path: &Path) -> Result<()> {
        match std::fs::remove_file(path) {
            Err(e) if e.kind() == ErrorKind::PermissionDenied => {
                let asides = (1..=MOST_REPLACED).map(|n| path.with_added_extension(if n == 1 { REPLACED.into() } else { format!("{REPLACED}{n}") }));
                asides.clone().for_each(|aside| _ = std::fs::remove_file(aside));
                asides.map(|aside| std::fs::rename(path, aside)).find(|moved| !moved.as_ref().is_err_and(|e| e.kind() == ErrorKind::PermissionDenied)).unwrap_or(Err(e))
            }
            done => done,
        }
    }
}
