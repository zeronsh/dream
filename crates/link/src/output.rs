use dream_base::Mapping;
use dream_base::par::par_for;
use std::ffi::OsString;
use std::fs::{File, Metadata, OpenOptions};
use std::io::{ErrorKind, Result, Write};
use std::os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt};
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};

const RUNNING_PROGRAMS_KEEP_THEIR_FILE: bool = cfg!(target_os = "linux");
const COMPARED_BLOCK: usize = 64 << 10;

pub fn write_executable(path: &Path, image: &[u8]) -> Result<Metadata> {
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
        match std::fs::symlink_metadata(path) {
            Ok(m) if !m.is_file() && !m.is_symlink() => {
                OpenOptions::new().write(true).open(path)?.write_all(image)?;
                return Ok(m);
            }
            Ok(_) => match std::fs::remove_file(path) {
                Err(e) if e.kind() != ErrorKind::NotFound => return Err(e),
                _ => {}
            },
            Err(e) if e.kind() == ErrorKind::NotFound => {}
            Err(e) => return Err(e),
        }
        match OpenOptions::new().read(true).write(true).create_new(true).mode(0o755).open(path) {
            Err(e) if e.kind() == ErrorKind::AlreadyExists => {}
            file => return rewrite(&file?, image),
        }
    }
}

pub fn write_library(path: &Path, image: &[u8]) -> Result<Metadata> {
    match std::fs::symlink_metadata(path) {
        Ok(m) if !m.is_file() => write_executable(path, image),
        _ => replace(path, image),
    }
}

fn reusable(path: &Path) -> Option<File> {
    let meta = std::fs::symlink_metadata(path).ok()?;
    let owned = meta.is_file() && meta.nlink() == 1 && meta.permissions().mode() & 0o100 != 0;
    owned.then(|| OpenOptions::new().read(true).write(true).open(path).ok())?
}

fn replace(path: &Path, image: &[u8]) -> Result<Metadata> {
    static NEXT: AtomicU32 = AtomicU32::new(0);
    let mut name = OsString::from(".");
    name.push(path.file_name().ok_or(ErrorKind::InvalidInput)?);
    name.push(format!(".{}.{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
    let new = path.with_file_name(name);
    let written = OpenOptions::new().read(true).write(true).create_new(true).mode(0o755).open(&new).and_then(|mut file| {
        file.write_all(image)?;
        std::fs::rename(&new, path)?;
        file.metadata()
    });
    if written.is_err() {
        std::fs::remove_file(&new).ok();
    }
    written
}

fn is_same(file: &File, image: &[u8]) -> Result<bool> {
    Ok(file.metadata()?.len() == image.len() as u64 && Mapping::lazy(file, image.len())?[..] == *image)
}

fn finish(file: &File) -> Result<Metadata> {
    file.set_modified(std::time::SystemTime::now())?;
    file.metadata()
}

fn rewrite(file: &File, image: &[u8]) -> Result<Metadata> {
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
