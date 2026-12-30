use crate::cli::{Cache, Options};
use crate::library::cache_directory;
use crate::modules;
use crate::turns::TURNS;
use dream_base::StrongHasher;
use dream_base::kept::{FRONT, Form, Front, form_of, front_of, is_of_this_boot};
use dream_base::system::{is_own, make_own_folder, new_own_file, shown, whole};
use std::fs::File;
use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Duration;

pub const STATE: &str = "state-";
pub const STORE: &str = "store";
pub const EDITOR: &str = "editor";
const STATES: &str = "states";
const PACKAGES: &str = "packages";
const PROJECT: &str = "of";

const MOST_BYTES: u64 = 512 << 20;
const LEAST_BYTES_OF_STATES: u64 = 128 << 20;
const MAY_BE_NAMED_SOON: Duration = Duration::from_secs(60);
const DAY: Duration = Duration::from_secs(24 * 60 * 60);
const KEPT_UNUSED: Duration = Duration::from_secs(7 * 24 * 60 * 60);
const KEPT_OF_OTHER_VERSIONS: Duration = Duration::from_secs(30 * 24 * 60 * 60);

fn all_states() -> Option<PathBuf> {
    cache_directory().map(|c| c.join(STATES))
}

fn folder_of(project: &Path) -> Option<(PathBuf, String)> {
    let project = whole(if project.as_os_str().is_empty() { Path::new(".") } else { project }).ok()?.to_str()?.to_owned();
    let mut h = StrongHasher::default();
    h.str(&project);
    Some((all_states()?.join(format!("{:016x}", h.finish().0)), project))
}

pub fn states_of(project: &Path) -> Option<PathBuf> {
    let (folder, project) = folder_of(project)?;
    let says = folder.join(PROJECT);
    let is_known = || File::open(&says).is_ok_and(|f| is_own(&f)) && std::fs::read(&says).is_ok_and(|t| t == project.as_bytes());
    if !is_known() {
        make_own_folder(&folder).ok()?;
        new_own_file(&says).ok()?.write_all(project.as_bytes()).ok()?;
    }
    is_known().then_some(folder)
}

#[derive(Clone)]
struct Entry {
    path: PathBuf,
    len: u64,
    unused: Duration,
}

fn entries(folder: &Path, is_wanted: impl Fn(&str) -> bool) -> Vec<Entry> {
    let all = std::fs::read_dir(folder).into_iter().flatten().flatten().filter(|e| e.file_name().to_str().is_some_and(&is_wanted));
    all.filter_map(|e| e.metadata().ok().map(|m| Entry { path: e.path(), len: m.len(), unused: m.modified().ok().and_then(|t| t.elapsed().ok()).unwrap_or_default() })).collect()
}
fn states_in(folder: &Path) -> Vec<Entry> {
    [folder.to_owned(), folder.join(EDITOR)].iter().flat_map(|f| entries(f, |n| n.starts_with(STATE))).collect()
}
fn fronts_in(folder: &Path) -> Vec<Entry> {
    [folder.to_owned(), folder.join(EDITOR)].iter().flat_map(|f| entries(f, |n| n.starts_with(FRONT))).collect()
}
pub fn beside(state: &Path) -> Vec<PathBuf> {
    let mut all = state.parent().map_or(vec![], |f| entries(f, |n| n.starts_with(STATE) && !n.contains('.')));
    all.retain(|e| e.path != state);
    all.sort_unstable_by_key(|e| e.unused);
    all.into_iter().map(|e| e.path).collect()
}
pub fn forget_fronts_of_nobody(folder: &Path) {
    let fronts = entries(folder, |n| n.starts_with(FRONT));
    if !fronts.is_empty() {
        let named: Vec<PathBuf> = entries(folder, |n| n.starts_with(STATE)).iter().filter_map(|e| Some(Front::path(folder, front_of(&File::open(&e.path).ok()?)?))).collect();
        delete(fronts.iter().filter(|f| f.unused > MAY_BE_NAMED_SOON && !named.contains(&f.path)));
    }
}
fn delete<'e>(all: impl IntoIterator<Item = &'e Entry>) {
    all.into_iter().for_each(|e| _ = std::fs::remove_file(&e.path));
}
fn delete_folder(folder: &Path) {
    delete(states_in(folder).iter().chain(&fronts_in(folder)));
    let _ = std::fs::remove_dir(folder.join(EDITOR));
    let _ = std::fs::remove_file(folder.join(PROJECT));
    let _ = std::fs::remove_dir(folder);
}

pub fn are_of_user(states: &Path) -> bool {
    all_states().is_some_and(|all| states.parent() == Some(&all))
}

pub fn of_other_trees(state: &Path) -> Vec<PathBuf> {
    let (Some(folder), Some(name)) = (state.parent(), state.file_name()) else { return vec![] };
    let Some(all) = all_states().filter(|all| folder.parent() == Some(all)) else { return vec![] };
    let mut found: Vec<Entry> = entries(&all, |_| true).iter().flat_map(|f| entries(&f.path, |n| Some(n) == name.to_str())).filter(|e| e.path != state).collect();
    found.sort_unstable_by_key(|e| e.unused);
    found.into_iter().map(|e| e.path).collect()
}

pub fn within(project: &Path) -> Option<PathBuf> {
    let project = whole(if project.as_os_str().is_empty() { Path::new(".") } else { project }).ok()?;
    let here = whole(Path::new(".")).ok()?;
    Some(here.strip_prefix(&project).map(Path::to_owned).unwrap_or_default())
}

fn keep_the_newest(mut states: Vec<Entry>, current: &Path, mut left: u64) {
    states.sort_unstable_by_key(|s| (s.path != current, s.unused));
    for s in &states {
        let is_left_over = s.unused > DAY && (s.path.extension().is_some() || !File::open(&s.path).is_ok_and(|f| is_of_this_boot(&f)));
        if s.path == current || s.unused < KEPT_UNUSED && !is_left_over && s.len <= left {
            left = left.saturating_sub(s.len);
        } else {
            let _ = std::fs::remove_file(&s.path);
        }
    }
}

pub fn make_room(state: &Path) {
    let Some(folder) = state.parent() else { return };
    let folder = if folder.ends_with(EDITOR) { folder.parent().unwrap_or(folder) } else { folder };
    let Some(all) = all_states().filter(|all| folder.parent() == Some(all)) else {
        return keep_the_newest(states_in(folder), state, MOST_BYTES);
    };
    let (mut states, mut fronts) = (vec![], 0);
    for other in entries(&all, |_| true) {
        let project = std::fs::read_to_string(other.path.join(PROJECT));
        let is_gone = project.is_ok_and(|p| std::fs::metadata(p).is_err_and(|e| e.kind() == ErrorKind::NotFound));
        let mut of_it = states_in(&other.path);
        if is_gone {
            delete(of_it.extract_if(.., |s| s.unused > DAY).collect::<Vec<_>>().iter());
        }
        if of_it.is_empty() && other.path != folder && (is_gone || other.unused > DAY) {
            delete_folder(&other.path);
        }
        fronts += fronts_in(&other.path).iter().map(|f| f.len).sum::<u64>();
        states.extend(of_it);
    }
    let of_stores: u64 = all.parent().map_or(0, |c| entries(&c.join(STORE), |_| true).iter().map(|e| e.len).sum());
    keep_the_newest(states, state, MOST_BYTES.saturating_sub(of_stores).max(LEAST_BYTES_OF_STATES).saturating_sub(fronts));
    [folder.to_owned(), folder.join(EDITOR)].iter().for_each(|f| forget_fronts_of_nobody(f));
    forget_other_versions(folder);
}

fn forget_other_versions(folder: &Path) {
    if let Ok(project) = std::fs::read_to_string(folder.join(PROJECT)) {
        let before = Path::new(&project).join(".dream");
        delete(states_in(&before).iter().chain(&entries(&before, |n| n == STORE)).filter(|e| e.unused > KEPT_UNUSED));
    }
    let Some(cache) = cache_directory() else { return };
    let current = modules::folder_on_disk();
    entries(&cache, |n| n.starts_with("std-")).iter().filter(|e| Some(&e.path) != current.as_ref() && e.unused > KEPT_OF_OTHER_VERSIONS).for_each(|e| _ = std::fs::remove_dir_all(&e.path));
}

fn is_kept_by_the_compiler(name: &str) -> bool {
    name.starts_with(STATE) || name.starts_with(FRONT) || [STORE, "apart", EDITOR, "fuzz", "fuzzing", "orders", "coverage"].contains(&name) || crate::cli::Command::ALL.iter().any(|c| c.name() == name)
}

fn check_that_all_is_ours(directory: &Path) -> Result<(), String> {
    let Ok(entries) = std::fs::read_dir(directory) else { return Ok(()) };
    let mut names: Vec<String> = entries.flatten().map(|e| e.file_name().to_string_lossy().into_owned()).collect();
    names.sort();
    let why = match names.iter().find(|n| !is_kept_by_the_compiler(n)) {
        Some(odd) => format!("`{odd}` in it does not come from the compiler"),
        None if names.is_empty() || names.iter().any(|n| n == STORE || n.starts_with(STATE)) => return Ok(()),
        None => "it has no definition store".into(),
    };
    Err(format!("nothing is deleted: {} was not made for `--cache` alone, {why}", directory.display()))
}

fn size_of(path: &Path) -> u64 {
    let Ok(m) = std::fs::symlink_metadata(path) else { return 0 };
    if !m.is_dir() {
        return m.len();
    }
    std::fs::read_dir(path).into_iter().flatten().flatten().map(|e| size_of(&e.path())).sum()
}

fn told(bytes: u64) -> String {
    match bytes {
        0..1000 => format!("{bytes} bytes"),
        1000..1_000_000 => format!("{:.1} KB", bytes as f64 / 1e3),
        _ => format!("{:.1} MB", bytes as f64 / 1e6),
    }
}

fn told_of_states(states: &[Entry]) -> String {
    let tight = states.iter().filter(|s| File::open(&s.path).is_ok_and(|f| form_of(&f) == Some(Form::Tight)));
    let (count, bytes) = tight.fold((0, 0), |(n, bytes), s| (n + 1, bytes + s.len));
    let all: u64 = states.iter().map(|s| s.len).sum();
    format!("{} (packed tightly: {count} with {}, packed for speed: {} with {})", told(all), told(bytes), states.len() - count, told(all - bytes))
}

pub fn clean(o: &Options) -> Result<ExitCode, String> {
    let place = o.inputs.first().cloned().unwrap_or_default();
    if !place.as_os_str().is_empty() && !place.is_dir() {
        return Err(format!("{} is no folder", place.display()));
    }
    let directory = match &o.cache {
        Cache::At(d) => d.clone(),
        _ => place.join(".dream"),
    };
    if matches!(o.cache, Cache::At(_)) {
        check_that_all_is_ours(&directory)?;
    }
    let remove = |path: &Path| {
        const TRIES_BESIDE_A_WRITER: usize = 20;
        let once = || std::fs::remove_dir_all(path);
        let is_filled_again = |r: &std::io::Result<()>| r.as_ref().is_err_and(|e| e.kind() == ErrorKind::DirectoryNotEmpty);
        let done = (1..TRIES_BESIDE_A_WRITER).map(|_| once()).find(|r| !is_filled_again(r)).unwrap_or_else(once);
        match done {
            Err(e) if e.kind() != ErrorKind::NotFound => Err(format!("cannot delete {}: {e}", path.display())),
            _ => Ok(()),
        }
    };
    let of_user = cache_directory().filter(|_| o.cache == Cache::Project);
    let own = of_user.as_ref().and_then(|_| folder_of(&place)).map(|f| f.0);
    let states: Vec<Entry> = [Some(directory.clone()), own.clone()].into_iter().flatten().flat_map(|f| [states_in(&f), fronts_in(&f)].concat()).collect();
    let kept: u64 = states.iter().map(|s| s.len).sum();
    println!("deleted: states of earlier builds, {}", told_of_states(&states));
    println!("deleted: programs and what else lay in {}, {}", directory.display(), told((size_of(&directory) + own.as_deref().map_or(0, size_of)).saturating_sub(kept)));
    remove(&directory)?;
    own.iter().try_for_each(|f| remove(f))?;
    let Some(cache) = of_user.filter(|c| c.is_dir()) else { return Ok(ExitCode::SUCCESS) };
    let of_others: Vec<Entry> = entries(&cache.join(STATES), |_| true).iter().flat_map(|f| [states_in(&f.path), fronts_in(&f.path)].concat()).collect();
    let is_ours = |n: &str| [STATES, STORE, PACKAGES, TURNS, "std", "std32", "fmt"].contains(&n) || n.starts_with("std-") || n.starts_with("std.") || n.starts_with("std32.") || n.starts_with("fmt.");
    let what = if o.check_all { "deleted" } else { "left for all projects" };
    println!("{what}: {}: compiled code {}, states {}, packages {}, std {}", shown(&cache).display(), told(size_of(&cache.join(STORE))), told_of_states(&of_others), told(size_of(&cache.join(PACKAGES))), told(entries(&cache, |n| n.starts_with("std") || n.starts_with("fmt")).iter().map(|e| size_of(&e.path)).sum()));
    if !o.check_all {
        println!("`dream clean --all` deletes that too");
        return Ok(ExitCode::SUCCESS);
    }
    for e in entries(&cache, is_ours) {
        if e.path.is_dir() { remove(&e.path)? } else { std::fs::remove_file(&e.path).map_err(|error| format!("cannot delete {}: {error}", e.path.display()))? }
    }
    let _ = std::fs::remove_dir(&cache);
    Ok(ExitCode::SUCCESS)
}
