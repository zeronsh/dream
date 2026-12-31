use dream_base::located::Located;
use super::{Folders, Wanted};
use crate::cli::Options;
use crate::modules::Stamp;
use dream_link::{LIBC, SharedLibrary};
use dream_obj::{Os, Target};
use std::path::{Path, PathBuf};

const UCRT: &str = "ucrtbase.dll";
const KNOWN_FILES: [(&str, &str); 2] = [(LIBC, UCRT), ("m", UCRT)];
const FUNCTIONS_OF_UCRT: &str = include_str!("../ucrtbase.txt");
const ONLY_NAMES: [&str; 2] = ["api-ms-win-", "ext-ms-"];
const WRITTEN_IN_HEADERS: [&str; 20] = [
    "printf", "fprintf", "sprintf", "snprintf", "vprintf", "vfprintf", "vsprintf", "vsnprintf", "scanf", "fscanf", "sscanf", "vscanf", "vfscanf", "vsscanf", "wprintf", "fwprintf", "swprintf", "wscanf", "fwscanf", "swscanf",
];

fn file_of(name: &str) -> String {
    let known = KNOWN_FILES.iter().find(|k| k.0 == name).map(|k| k.1.to_owned());
    known.unwrap_or_else(|| if name.to_ascii_lowercase().ends_with(".dll") { name.to_owned() } else { format!("{name}.dll") })
}

fn is_program(path: &Path) -> bool {
    use std::io::Read;
    let mut head = [0; 2];
    std::fs::File::open(path.located()).is_ok_and(|mut f| f.read_exact(&mut head).is_ok() && head == *b"MZ")
}

pub fn is_library(output: &Path) -> bool {
    output.extension().is_some_and(|e| e.eq_ignore_ascii_case("dll"))
}

pub fn is_archive(output: &Path) -> bool {
    output.extension().is_some_and(|e| e.eq_ignore_ascii_case("lib") || e.eq_ignore_ascii_case("a"))
}

pub fn tell_of_another_kind(path: &Path, is_import_library: bool) {
    let Some(was_import_library) = std::fs::read(path.located()).ok().and_then(|bytes| dream_link::is_import_library(&bytes)) else { return };
    if was_import_library == is_import_library {
        return;
    }
    const KINDS: [&str; 2] = ["a static library", "the import library of a `.dll`"];
    let (was, is) = (KINDS[was_import_library as usize], KINDS[is_import_library as usize]);
    crate::diagnostics::warn(&format!("{} was {was}, and this build writes {is} over it: give one of the two another name", path.display()));
}

pub fn written_beside(o: &Options, output: &Path) -> Result<Option<Stamp>, String> {
    if o.target.os != Os::Windows || o.target.into_host {
        return Ok(None);
    }
    let path = output.with_extension("lib");
    let file = output.file_name().and_then(|f| f.to_str()).ok_or("the file of a library needs a name in UTF-8")?;
    let library = std::fs::read(output.located()).map_err(|e| format!("cannot read {}: {e}", output.display()))?;
    let imports = dream_link::import_library(file, &library).ok_or_else(|| format!("{} is no library", output.display()))?;
    tell_of_another_kind(&path, true);
    crate::own_program::write_beside(&path, imports.as_ref()).map(Some)
}

fn is_only_a_name(name: &str) -> bool {
    ONLY_NAMES.iter().any(|n| name.to_ascii_lowercase().starts_with(n))
}

fn unseen(name: &str) -> SharedLibrary {
    let file = file_of(name);
    if file == UCRT { SharedLibrary::with_functions(name, &file, FUNCTIONS_OF_UCRT.lines()) } else { SharedLibrary::unchecked(name, &file) }
}

pub fn find(folders: Folders<'_>, name: &str, _: Target) -> Option<PathBuf> {
    let file = file_of(name);
    folders.iter().cloned().chain(dream_base::system::folder_of_libraries()).map(|d| d.join(&file)).find(|p| is_program(p))
}

pub fn library(folders: Folders<'_>, name: &str, target: Target) -> Result<SharedLibrary, String> {
    if let Some(path) = find(folders, name, target) {
        let bytes = std::fs::read(path.located()).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        let file = path.file_name().and_then(|f| f.to_str()).ok_or("the file of a library needs a name in UTF-8")?;
        return SharedLibrary::read_of_windows(name, file, &bytes).ok_or_else(|| format!("{} is no shared library for this target", path.display()));
    }
    if target != Target::host() || is_only_a_name(name) {
        return Ok(unseen(name));
    }
    Err(format!("the library `{name}` is not installed: there is no `{}` in the folder of the system; `--library-path=FOLDER` names another one", file_of(name)))
}

pub fn check_functions(imports: &[Wanted<'_>]) -> Result<(), String> {
    match imports.iter().find(|i| i.2) {
        Some((symbol, ..)) => Err(format!("Windows starts no program that names a function it lacks, so `{symbol}` cannot be `@optional`: open its library with `Library.open` and ask that")),
        None => Ok(()),
    }
}

pub fn is_written_in_headers(library: &SharedLibrary, symbol: &str) -> bool {
    library.file == UCRT && WRITTEN_IN_HEADERS.contains(&symbol)
}

pub fn add_folders_of_libraries(o: &Options) {
    if o.target.os != Os::Windows || o.library_path.is_empty() {
        return;
    }
    let before = std::env::var_os("PATH").unwrap_or_default();
    let whole = o.library_path.iter().filter_map(|p| dream_base::system::whole(p).ok());
    if let Ok(all) = std::env::join_paths(whole.chain(std::env::split_paths(&before))) {
        unsafe { std::env::set_var("PATH", all) };
    }
}
