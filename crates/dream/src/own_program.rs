use crate::cli::{Command, Options};
use crate::modules::{FileState, Stamp};
use crate::process;
use dream_link::{is_left_over, remove_unless_taken, write_executable, write_library, write_text, write_unless_taken};
use std::ffi::OsStr;
use std::fs::{File, TryLockError};
use std::io::Result;
use std::path::{Path, PathBuf};
use std::sync::Mutex;

const BESIDE: char = '+';
const MADE_WITH_IT: [&str; 2] = ["tests", "map"];

struct Held {
    file: File,
    is_named_by_the_user: bool,
}

static HELD: Mutex<Option<Held>> = Mutex::new(None);
static WRITTEN_BESIDE: Mutex<Vec<Stamp>> = Mutex::new(vec![]);
static ALONE: Mutex<Option<File>> = Mutex::new(None);
const HOLDS_THE_FOLDER: &str = "DREAM_HOLDS_THE_FOLDER";

pub fn is_started(o: &Options) -> bool {
    matches!(o.command, Command::Run | Command::Test | Command::Bench) && !o.no_run
}

fn has_places(o: &Options, output: &Path) -> bool {
    matches!(o.command, Command::Run | Command::Test | Command::Bench) && o.output.is_none() && output != Path::new(process::NOWHERE) && !process::is_passing(o, output)
}

fn place(output: &Path, n: usize) -> PathBuf {
    if n == 1 {
        return output.into();
    }
    let end = output.extension().filter(|end| *end == "exe" || *end == "wasm");
    let mut name = if end.is_some() { output.file_stem() } else { output.file_name() }.unwrap_or_default().to_owned();
    name.push(format!("{BESIDE}{n}"));
    output.with_file_name(name).with_added_extension(end.unwrap_or_default())
}

pub fn write(o: &Options, output: &Path, image: &[u8], as_library: bool) -> Result<Stamp> {
    let stamp = |path: &Path, facts| Stamp { path: path.into(), state: FileState::from(&facts) };
    let held = |made: Stamp| {
        if !is_started(o) || !made.is_file() || hold(o, &made) {
            return Some(made);
        }
        let again = Stamp::of(&made.path);
        if hold(o, &again) && std::fs::read(&made.path).is_ok_and(|bytes| bytes == image) {
            return Some(again);
        }
        *HELD.lock().unwrap() = None;
        None
    };
    if !has_places(o, output) {
        loop {
            let made = stamp(output, if as_library { write_library(output, image)? } else { write_executable(output, image)? });
            if let Some(made) = held(made) {
                return Ok(made);
            }
        }
    }
    let mut n = 1;
    loop {
        let path = place(output, n);
        let Some(facts) = write_unless_taken(&path, image)? else {
            n += 1;
            continue;
        };
        if let Some(made) = held(stamp(&path, facts)) {
            clear(output, n);
            return Ok(made);
        }
        let_go();
        n = 1;
    }
}

pub fn hold(o: &Options, program: &Stamp) -> bool {
    let Ok(file) = File::open(&program.path) else { return false };
    if matches!(file.try_lock_shared(), Err(TryLockError::WouldBlock)) || !program.is_current() {
        return false;
    }
    *HELD.lock().unwrap() = Some(Held { file, is_named_by_the_user: o.output.is_some() });
    true
}

pub fn let_go() {
    *HELD.lock().unwrap() = None;
    *ALONE.lock().unwrap() = None;
}

pub fn write_beside(path: &Path, bytes: &[u8]) -> std::result::Result<Stamp, String> {
    let facts = write_text(path, bytes).map_err(|e| format!("cannot write {}: {e}", path.display()))?;
    let stamp = Stamp { path: path.into(), state: FileState::from(&facts) };
    let mut all = WRITTEN_BESIDE.lock().unwrap();
    all.retain(|s| s.path != path);
    all.push(stamp.clone());
    Ok(stamp)
}

pub fn stamp_beside(path: &Path) -> Stamp {
    WRITTEN_BESIDE.lock().unwrap().iter().find(|s| s.path == path).cloned().unwrap_or_else(|| Stamp::of(path))
}

pub fn alone_in<T>(folder: &Path, run: impl FnOnce() -> T) -> T {
    let folder = if folder.as_os_str().is_empty() { Path::new(".") } else { folder };
    if std::env::var_os(HOLDS_THE_FOLDER).is_none() {
        if let Ok(file) = process::file_to_lock(folder) {
            if matches!(file.try_lock(), Err(TryLockError::WouldBlock)) {
                crate::diagnostics::remark(&format!("another `dream` writes to {}, and this one waits for it", folder.display()));
                let _ = file.lock();
            }
            *ALONE.lock().unwrap() = Some(file);
        }
    }
    let done = run();
    *ALONE.lock().unwrap() = None;
    done
}

pub fn tell_who_holds(command: &mut std::process::Command) -> &mut std::process::Command {
    command.env(HOLDS_THE_FOLDER, "1")
}

pub fn keep_for_engine() -> Result<()> {
    HELD.lock().unwrap().as_ref().filter(|h| !h.is_named_by_the_user).map_or(Ok(()), |h| process::leave_open(&h.file))
}

pub fn has_started() {
    HELD.lock().unwrap().take_if(|h| h.is_named_by_the_user);
}

pub fn clear_beside(output: &Path, own: &Path) {
    if own == output && place(output, 2).exists() {
        clear(output, 1);
    }
}

fn clear(output: &Path, own: usize) {
    let folder = output.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let Some(name) = output.file_name().map(OsStr::to_owned) else { return };
    let is_a_place = |entry: &OsStr| number(entry, output).is_some_and(|n| n > own);
    for entry in std::fs::read_dir(folder).into_iter().flatten().flatten().map(|e| e.file_name()).filter(|e| *e != name) {
        let path = folder.join(&entry);
        if (is_a_place(&entry) || is_left_over(&entry, output)) && remove_unless_taken(&path).is_ok_and(|gone| gone) {
            MADE_WITH_IT.iter().for_each(|end| _ = std::fs::remove_file(path.with_added_extension(end)));
        }
    }
}

fn number(entry: &OsStr, output: &Path) -> Option<usize> {
    let digits = entry.to_str()?.rsplit_once(BESIDE)?.1.trim_end_matches(".exe").trim_end_matches(".wasm");
    digits.parse().ok().filter(|n| *n > 1 && place(output, *n).file_name() == Some(entry))
}
