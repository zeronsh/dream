use dream_base::Mapping;
use dream_base::system::{Facts, Positioned};
use system::{A_RUNNING_PROGRAM_CAN_BE_REPLACED, RUNNING_PROGRAMS_KEEP_THEIR_FILE, create_program, has_one_name, is_runnable, make_way};
use dream_base::par::par_for;
use std::ffi::OsString;
use std::fs::{File, OpenOptions};
use std::io::{ErrorKind, Result, Write};
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};

const COMPARED_BLOCK: usize = 64 << 10;

pub fn write_executable(path: &Path, image: &[u8]) -> Result<Facts> {
    loop {
        if let Some(file) = reusable(path) {
            if RUNNING_PROGRAMS_KEEP_THEIR_FILE {
                return rewrite(&file, image);
            }
            if is_same(&file, image)? {
                return finish(&file);
            }
            return replace(path, image);
        }
        let found = std::fs::symlink_metadata(path);
        let is_nothing = found.as_ref().is_err_and(|e| e.kind() == ErrorKind::NotFound);
        if !is_nothing && found.as_ref().map_or_else(|_| is_device(path), |m| !m.is_file() && !m.is_symlink()) {
            OpenOptions::new().write(true).open(path)?.write_all(image)?;
            return Facts::of(path);
        }
        match found {
            Ok(_) if A_RUNNING_PROGRAM_CAN_BE_REPLACED => return replace(path, image),
            Ok(_) => match make_way(path) {
                Err(e) if e.kind() != ErrorKind::NotFound => return Err(e),
                _ => {}
            },
            Err(e) if e.kind() == ErrorKind::NotFound => {}
            Err(e) => return Err(e),
        }
        match create_program(path) {
            Err(e) if e.kind() == ErrorKind::AlreadyExists => {}
            file => return rewrite(&file?, image),
        }
    }
}

pub fn write_library(path: &Path, image: &[u8]) -> Result<Facts> {
    match std::fs::symlink_metadata(path) {
        Ok(m) if !m.is_file() => write_executable(path, image),
        _ => replace(path, image),
    }
}

fn is_device(path: &Path) -> bool {
    Facts::of(path).is_ok_and(|f| !f.is_file && !f.is_folder)
}

fn reusable(path: &Path) -> Option<File> {
    let meta = std::fs::symlink_metadata(path).ok()?;
    let owned = meta.is_file() && is_runnable(&meta);
    let file = owned.then(|| OpenOptions::new().read(true).write(RUNNING_PROGRAMS_KEEP_THEIR_FILE).open(path).ok())??;
    has_one_name(&file).then_some(file)
}

fn replace(path: &Path, image: &[u8]) -> Result<Facts> {
    static NEXT: AtomicU32 = AtomicU32::new(0);
    let mut name = OsString::from(".");
    name.push(path.file_name().ok_or(ErrorKind::InvalidInput)?);
    name.push(format!(".{}.{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
    let new = path.with_file_name(name);
    let written = create_program(&new).and_then(|mut file| {
        file.write_all(image)?;
        std::fs::rename(&new, path)?;
        Facts::of_file(&file)
    });
    if written.is_err() {
        std::fs::remove_file(&new).ok();
    }
    written
}

fn is_same(file: &File, image: &[u8]) -> Result<bool> {
    Ok(file.metadata()?.len() == image.len() as u64 && Mapping::lazy(file, image.len())?[..] == *image)
}

fn finish(file: &File) -> Result<Facts> {
    file.set_modified(std::time::SystemTime::now())?;
    Facts::of_file(file)
}

fn rewrite(file: &File, image: &[u8]) -> Result<Facts> {
    file.lock()?;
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
    use std::io::Result;
    use std::os::unix::fs::{MetadataExt, OpenOptionsExt, PermissionsExt};
    use std::path::Path;

    pub const RUNNING_PROGRAMS_KEEP_THEIR_FILE: bool = cfg!(any(target_os = "linux", target_os = "freebsd"));
    pub const A_RUNNING_PROGRAM_CAN_BE_REPLACED: bool = true;

    pub fn create_program(path: &Path) -> Result<File> {
        File::options().read(true).write(true).create_new(true).mode(0o755).open(path)
    }
    pub fn is_runnable(m: &Metadata) -> bool {
        m.nlink() == 1 && m.permissions().mode() & 0o100 != 0
    }
    pub fn has_one_name(_: &File) -> bool {
        true
    }
    pub fn make_way(path: &Path) -> Result<()> {
        std::fs::remove_file(path)
    }
}

#[cfg(windows)]
mod system {
    use dream_base::system::Facts;
    use std::fs::{File, Metadata};
    use std::io::{ErrorKind, Result};
    use std::path::Path;

    pub const RUNNING_PROGRAMS_KEEP_THEIR_FILE: bool = true;
    pub const A_RUNNING_PROGRAM_CAN_BE_REPLACED: bool = false;
    const REPLACED: &str = "replaced";

    pub fn create_program(path: &Path) -> Result<File> {
        File::options().read(true).write(true).create_new(true).open(path)
    }
    pub fn is_runnable(_: &Metadata) -> bool {
        true
    }
    pub fn has_one_name(file: &File) -> bool {
        Facts::of_file(file).is_ok_and(|f| f.links == 1)
    }
    pub fn make_way(path: &Path) -> Result<()> {
        match std::fs::remove_file(path) {
            Err(e) if e.kind() == ErrorKind::PermissionDenied => {
                let aside = path.with_added_extension(REPLACED);
                std::fs::remove_file(&aside).ok();
                std::fs::rename(path, aside)
            }
            done => done,
        }
    }
}
