use dream_base::located::Located;
use super::Folders;
use dream_link::{LIBC, SharedLibrary};
use dream_obj::{Arch, Os, Target, WORDS_OF_LIBC_ON_FREEBSD};
use std::path::{Path, PathBuf};

const FOLDERS: [&str; 5] = ["/usr/local/lib", "/lib64", "/usr/lib64", "/usr/lib", "/lib"];
const FOLDERS_OF_X64: [&str; 3] = ["/usr/local/lib/x86_64-linux-gnu", "/lib/x86_64-linux-gnu", "/usr/lib/x86_64-linux-gnu"];
const FOLDERS_OF_ARM: [&str; 4] = ["/usr/local/lib/aarch64-linux-gnu", "/lib/aarch64-linux-gnu", "/usr/lib/aarch64-linux-gnu", "/usr/aarch64-linux-gnu/lib"];
const FOLDERS_OF_RISCV: [&str; 4] = ["/usr/local/lib/riscv64-linux-gnu", "/lib/riscv64-linux-gnu", "/usr/lib/riscv64-linux-gnu", "/usr/riscv64-linux-gnu/lib"];
const FOLDERS_OF_FREEBSD: [&str; 3] = ["/lib", "/usr/lib", "/usr/local/lib"];
const NUMBER_OF_SYSTEM: usize = 7;
const FREEBSD: u8 = 9;
const NUMBER_OF_MACHINE: usize = 18;
const KNOWN_FILES: [(&str, &str); 1] = [(LIBC, "libc.so.6")];
const KNOWN_FILES_OF_FREEBSD: [(&str, &str); 5] = [(LIBC, "libc.so.7"), ("dl", "libc.so.7"), ("m", "libm.so.5"), ("pthread", "libthr.so.3"), ("thr", "libthr.so.3")];
const FUNCTIONS_OF_FREEBSD: &str = include_str!("../freebsd.txt");

fn known_file(name: &str, os: Os) -> Option<&'static str> {
    let known = if os == Os::FreeBsd { &KNOWN_FILES_OF_FREEBSD[..] } else { &KNOWN_FILES };
    known.iter().find(|k| k.0 == name).map(|k| k.1)
}

fn promised_by_freebsd(name: &str, file: &str, arch: Arch) -> Option<SharedLibrary> {
    let versions = |part: String| {
        let (_, rest) = FUNCTIONS_OF_FREEBSD.split_once(&part)?;
        Some(rest.lines().map_while(|l| l.split_once(' ')))
    };
    let only_there = if arch == Arch::A64 { versions(format!("{file}-on-ARM\n")) } else { None };
    Some(SharedLibrary::with_versions(name, file, versions(format!("{file}\n"))?.chain(only_there.into_iter().flatten())))
}

fn with_words_of_the_program(mut library: SharedLibrary, os: Os) -> SharedLibrary {
    if os == Os::FreeBsd && library.name == LIBC {
        library.also.push(SharedLibrary::with_functions(LIBC, &library.file, WORDS_OF_LIBC_ON_FREEBSD.into_iter()));
    }
    library
}

fn number_of(file: &str, start: &str) -> Option<Vec<u64>> {
    let rest = file.strip_prefix(start)?;
    rest.split('.').skip(1).map(|n| n.parse().ok()).collect()
}

fn is_elf(path: &Path, target: Target) -> bool {
    use std::io::Read;
    let number = match target.arch {
        Arch::A64 => 183u16,
        Arch::Rv64 => 243,
        _ => 62,
    };
    let mut head = [0; NUMBER_OF_MACHINE + 2];
    std::fs::File::open(path.located()).is_ok_and(|mut f| f.read_exact(&mut head).is_ok() && head.starts_with(b"\x7fELF") && (head[NUMBER_OF_SYSTEM] == FREEBSD) == (target.os == Os::FreeBsd) && head[NUMBER_OF_MACHINE..] == number.to_le_bytes())
}

pub fn find(folders: Folders<'_>, name: &str, target: Target) -> Option<PathBuf> {
    let known = known_file(name, target.os);
    let start = file_of(name);
    let (own, shared) = match target.arch {
        _ if target.os == Os::FreeBsd => (&FOLDERS_OF_FREEBSD[..], &[][..]),
        Arch::A64 => (&FOLDERS_OF_ARM[..], &FOLDERS[..]),
        Arch::Rv64 => (&FOLDERS_OF_RISCV[..], &FOLDERS[..]),
        _ => (&FOLDERS_OF_X64[..], &FOLDERS[..]),
    };
    for folder in folders.iter().map(PathBuf::as_path).chain(own.iter().chain(shared).map(Path::new)) {
        let named = folder.join(known.unwrap_or(&start));
        if is_elf(&named, target) {
            return Some(named);
        }
        let Ok(entries) = std::fs::read_dir(folder.located()) else { continue };
        let versions = entries.flatten().filter_map(|e| {
            let number = number_of(e.file_name().to_str()?, &start)?;
            Some((number, folder.join(e.file_name())))
        });
        let mut versions: Vec<_> = versions.collect();
        versions.sort();
        if let Some((_, path)) = versions.into_iter().rev().find(|v| is_elf(&v.1, target)) {
            return Some(path);
        }
    }
    None
}

fn file_of(name: &str) -> String {
    if name.contains(".so") { name.to_owned() } else { format!("lib{name}.so") }
}

pub fn library(folders: Folders<'_>, name: &str, target: Target) -> Result<SharedLibrary, String> {
    if let Some(path) = find(folders, name, target) {
        let bytes = std::fs::read(path.located()).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        let file = path.file_name().and_then(|f| f.to_str()).ok_or("the file of a library needs a name in UTF-8")?;
        let library = SharedLibrary::read(name, file, &bytes, target.arch).ok_or_else(|| format!("{} is no shared library for this target", path.display()))?;
        return Ok(with_words_of_the_program(library, target.os));
    }
    if target != Target::host() {
        let file = known_file(name, target.os).map_or_else(|| file_of(name), str::to_owned);
        let promised = if target.os == Os::FreeBsd { promised_by_freebsd(name, &file, target.arch) } else { None };
        return Ok(with_words_of_the_program(promised.unwrap_or_else(|| SharedLibrary::unchecked(name, &file)), target.os));
    }
    Err(format!("the library `{name}` is not installed: there is no `{}` in the folders of the system; `--library-path=FOLDER` names another one", file_of(name)))
}

pub fn folder_at_start(folder: &str) -> Option<String> {
    (folder.starts_with('/') || folder == "$ORIGIN" || folder.starts_with("$ORIGIN/")).then(|| folder.to_owned())
}
