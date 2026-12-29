use crate::cli::{Command, Engine, Options};
use crate::diagnostics::{self, Shown};
use crate::process;
use crate::modules::{FileState, Stamp};
use dream_base::located::Located;
use dream_base::hash::hash_bytes_seeded;
use dream_base::{FxHashMap, Hash128, SourceMap, StrongHasher, Text};
use dream_obj::Target;
use dream_store::{Kind, Store, key};
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

const STAMPS_AT_ONCE: usize = 64;
const WORTH_THREADS: usize = 512;
const ASKED_OF_THE_SYSTEM: [&str; 14] = ["DREAM_STD", "DREAM_SHADERS", "DREAM_BREAK", "DREAM_PACKAGES", "DREAM_SEARCH_PROOFS", "DREAM_SKIP_PASS", "DREAM_OPT_LEVEL", "DREAM_CPU", "DREAM_VERIFY", "DREAM_NOISE", "DREAM_PRINT_AFTER", "DREAM_PRINT_FUNC", "DREAM_TIME_PASSES", "SDKROOT"];

pub fn build_key(o: &Options, root: &Path, output: &Path) -> Option<Hash128> {
    key_from(o, &dream_base::located::project()?, root, output)
}

pub fn key_from(o: &Options, here: &Path, root: &Path, output: &Path) -> Option<Hash128> {
    key_of(o, here, root, Some(output))
}

pub fn key_of_all_modes(o: &Options, here: &Path, root: &Path) -> Option<Hash128> {
    key_of(o, here, root, None).filter(|_| matches!(o.command, Command::Build | Command::Run) && !o.of_packages && !o.exports_of_std)
}

pub fn key_of_the_program(o: &Options, root: &Path, tells: bool) -> Option<Hash128> {
    let is_alike = matches!(o.command, Command::Build | Command::Run) && o.engine == Engine::Optimizing && o.target.plain() == Target::host() && o.library_path.is_empty() && !o.of_packages && !o.exports_of_std;
    let either = Options { command: Command::Build, ..o.clone() };
    let of_build = is_alike.then(|| key_of(&either, &dream_base::located::project()?, root, Some(Path::new(process::NOWHERE))))??;
    let mut h = StrongHasher::default();
    h.u64(of_build.0).u64(of_build.1).u64(tells as u64);
    Some(key(Kind::Build, h.finish()))
}

fn key_of(o: &Options, here: &Path, root: &Path, output: Option<&Path>) -> Option<Hash128> {
    let Options {
        command, engine, cpu, target, systems, library_path, rpath, debug_info,
        strip, small, fuzz, orders, coverage, leaks, check_all, check_proofs, check_facts, count_checks, validate, accept_assume, no_assume, locked, accept, of_packages, exports_of_std,
        builds_each: _, inputs: _, output: _, target_given: _, line: _, crash: _, program_args: _, remark: _, trace: _, limit: _, says: _, chance: _, corpus: _, emit: _, run: _, no_run: _, jobs: _, time: _, again: _, commit: _, folder: _,
        check_only: _, words: _, search: _, range: _, shape: _, tokens_only: _, cache: _, diagnostics: _, color: _, progress: _,
    } = o;
    let mut h = StrongHasher::default();
    h.str(cpu.as_str()).str(target.name());
    systems.words().iter().for_each(|w| _ = h.u64((*w).into()));
    if let Some(output) = output {
        h.u64(if *command == Command::Fix { Command::Check } else { *command } as u64).u64(*engine as u64).u64(debug_info.map_or(2, |d| d as u64)).u64((*strip as u64) << 1 | *small as u64).bytes(output.as_os_str().as_encoded_bytes());
    }
    let chosen = [fuzz, orders, coverage, leaks, check_all, check_proofs, check_facts, count_checks, validate, accept_assume, locked, accept, of_packages, exports_of_std];
    h.u64(chosen.iter().fold(0, |all, is_chosen| all << 1 | **is_chosen as u64));
    h.u64(diagnostics::style()).u64(crate::driver::returning(o) as u64).u64(crate::driver::tells_of_the_rest(o) as u64).u64(crate::driver::closes_what_ended(o) as u64).u64(crate::driver::closes_every_page(o) as u64);
    h.u64(no_assume.as_ref().map_or(0, |all| all.len() as u64 + 1));
    no_assume.iter().flatten().for_each(|m| _ = h.str(m));
    h.u64(library_path.len() as u64);
    for folder in library_path.iter().map(|p| p.as_os_str()).chain(rpath.iter().map(OsStr::new)) {
        h.bytes(folder.as_encoded_bytes());
    }
    for path in [here, root] {
        h.bytes(path.as_os_str().as_encoded_bytes());
    }
    for name in ASKED_OF_THE_SYSTEM {
        h.bytes(std::env::var_os(name).unwrap_or_default().as_encoded_bytes());
    }
    for (path, bytes) in std::env::var_os("DREAM_PACKAGES").iter().flat_map(|folder| dream_package::official::all_below(Path::new(folder))) {
        h.str(&path).bytes(&bytes);
    }
    Some(key(Kind::Build, h.finish()))
}

pub fn what_makes_it_another_program(o: &Options) -> Vec<String> {
    let usual = if o.command == Command::Bench { Engine::Optimizing } else { Engine::Fast };
    let of_target = if o.target.is_wasm() { o.target.name() } else { Target::host().name() };
    let chosen = [
        (o.engine != usual, format!("{:?}", o.engine)),
        (o.target.name() != of_target, o.target.name().to_string()),
        (o.cpu != o.target.baseline_name(), o.cpu.as_str().to_string()),
        (o.debug_info.is_some(), format!("{:?}", o.debug_info)),
        (o.strip, "strip".into()),
        (o.small, "small".into()),
        (o.validate, "validate".into()),
        (!o.library_path.is_empty(), format!("{:?}", o.library_path)),
        (!o.rpath.is_empty(), format!("{:?}", o.rpath)),
    ];
    chosen.into_iter().filter(|c| c.0).map(|c| c.1).collect()
}

fn put_stamp(out: &mut Vec<u8>, s: &Stamp) {
    let path = s.path.as_os_str().as_encoded_bytes();
    let words = match s.state {
        None => [0, 0, 0, 0, u64::MAX, 0],
        Some(FileState::Unreadable) => [1, 0, 0, 0, u64::MAX, 0],
        Some(FileState::Folder(h)) => [2, h.0, h.1, 0, u64::MAX, 0],
        Some(FileState::Modules(h)) => [3, h.0, h.1, 0, u64::MAX, 0],
        Some(FileState::File { modified, changed, size, inode }) => [modified.0 as u64, modified.1 as u64, changed.0 as u64, changed.1 as u64, size, inode],
    };
    out.extend((path.len() as u64).to_le_bytes());
    out.extend(words.map(u64::to_le_bytes).concat());
    out.extend(path);
}

const HOLDS: u64 = 4;

fn put_text(out: &mut Vec<u8>, path: &Path, h: Hash128) {
    let path = path.as_os_str().as_encoded_bytes();
    out.extend((path.len() as u64).to_le_bytes());
    out.extend([HOLDS, h.0, h.1, 0, u64::MAX, 0].map(u64::to_le_bytes).concat());
    out.extend(path);
}

fn hash_of(text: &[u8]) -> Hash128 {
    let seeds = [0x9e37_79b9_7f4a_7c15, 0xd1b5_4a32_d192_ed03].map(|seed: u64| seed ^ text.len() as u64);
    Hash128(hash_bytes_seeded(text, seeds[0]), hash_bytes_seeded(text, seeds[1]))
}

pub fn bytes_of(s: &Stamp) -> Vec<u8> {
    let mut out = vec![];
    put_stamp(&mut out, s);
    out
}

pub fn all_current(stamps: &[u8]) -> bool {
    unchanged(stamps) == Some(true)
}

fn shown_if_unchanged(data: &[u8]) -> Option<(Shown, Option<Stamp>)> {
    let (failed, data) = data.split_first()?;
    let (len, data) = data.split_at_checked(8)?;
    let (text, stamps) = data.split_at_checked(u64::from_le_bytes(len.try_into().unwrap()) as usize)?;
    let made = first(stamps);
    unchanged(stamps)?.then(|| (Shown { failed: *failed != 0, text: String::from_utf8_lossy(text).into_owned() }, made))
}

enum Seen {
    Stamp(Stamp),
    Text(PathBuf, Hash128),
}
impl Seen {
    fn is_current(&self) -> bool {
        match self {
            Seen::Stamp(s) => s.is_current(),
            Seen::Text(path, h) => std::fs::read(path.located()).is_ok_and(|text| hash_of(&text) == *h),
        }
    }
}

fn take_seen(data: &mut &[u8]) -> Option<Seen> {
    let mut word = || {
        let (head, rest) = data.split_at_checked(8)?;
        *data = rest;
        Some(u64::from_le_bytes(head.try_into().unwrap()))
    };
    let len = word()? as usize;
    let words = [word()?, word()?, word()?, word()?, word()?, word()?];
    let (path, rest) = data.split_at_checked(len)?;
    *data = rest;
    let path = process::path_from_bytes(path.to_vec());
    let state = match words {
        [HOLDS, a, b, _, u64::MAX, _] => return Some(Seen::Text(path, Hash128(a, b))),
        [0, _, _, _, u64::MAX, _] => None,
        [1, _, _, _, u64::MAX, _] => Some(FileState::Unreadable),
        [2, a, b, _, u64::MAX, _] => Some(FileState::Folder(Hash128(a, b))),
        [_, a, b, _, u64::MAX, _] => Some(FileState::Modules(Hash128(a, b))),
        [seconds, nanos, changed, changed_nanos, size, inode] => Some(FileState::File { modified: (seconds as i64, nanos as i64), changed: (changed as i64, changed_nanos as i64), size, inode }),
    };
    Some(Seen::Stamp(Stamp { path, state }))
}

fn first(mut stamps: &[u8]) -> Option<Stamp> {
    let Seen::Stamp(s) = take_seen(&mut stamps)? else { return None };
    Some(s)
}

fn unchanged(mut data: &[u8]) -> Option<bool> {
    let mut all = vec![];
    while !data.is_empty() {
        all.push(take_seen(&mut data)?);
    }
    if all.len() < WORTH_THREADS {
        return Some(all.iter().all(Seen::is_current));
    }
    let is_changed = AtomicBool::new(false);
    dream_base::par::par_map(all.len(), STAMPS_AT_ONCE, |i| if !is_changed.load(Ordering::Relaxed) && !all[i].is_current() { is_changed.store(true, Ordering::Relaxed) });
    Some(!is_changed.into_inner())
}

pub fn current(store: &Store, key: Hash128, now: Duration) -> Option<(Shown, Option<Stamp>, Option<Vec<u8>>)> {
    let data = store.get(key)?;
    let (shown, made) = shown_if_unchanged(data)?;
    Some((shown, made, without_texts(data, now)))
}

pub fn made_by_another(store: &Store, key: Hash128) -> Option<(Shown, Option<Vec<u8>>, Vec<u8>)> {
    let data = store.get(key)?;
    let (shown, made) = shown_if_unchanged(data)?;
    if shown.failed {
        return Some((shown, None, data.to_vec()));
    }
    let made = made?;
    let program = std::fs::read(made.path.located()).ok()?;
    made.is_current().then(|| (shown, Some(program), data.to_vec()))
}

pub fn with_program(data: &[u8], program: &Stamp) -> Option<Vec<u8>> {
    let stamps = 9 + u64::from_le_bytes(data.get(1..9)?.try_into().unwrap()) as usize;
    let mut rest = &data[stamps..];
    take_seen(&mut rest)?;
    let mut out = data[..stamps].to_vec();
    put_stamp(&mut out, program);
    out.extend(rest);
    Some(out)
}

fn without_texts(data: &[u8], now: Duration) -> Option<Vec<u8>> {
    let stamps = 9 + u64::from_le_bytes(data.get(1..9)?.try_into().unwrap()) as usize;
    let (mut rest, mut out) = (&data[stamps..], data[..stamps].to_vec());
    let mut has_texts = false;
    while !rest.is_empty() {
        match take_seen(&mut rest)? {
            Seen::Stamp(s) if s.state.is_some_and(|f| !f.is_settled(now)) => return None,
            Seen::Stamp(s) => put_stamp(&mut out, &s),
            Seen::Text(..) => has_texts = true,
        }
    }
    has_texts.then_some(out)
}

pub fn record<'a>(store: &Store, keys: impl Iterator<Item = (Hash128, &'a Shown)>, began: Duration, sources: &[Stamp], written: &[Stamp], texts: &SourceMap) {
    let fresh: Vec<&Stamp> = sources.iter().filter(|s| s.state.is_some_and(|f| !f.is_settled(began))).collect();
    let read: FxHashMap<&Path, &Text> = if fresh.is_empty() { FxHashMap::default() } else { texts.files.iter().chain(texts.texts.iter()).map(|f| (&*f.path, &f.text)).collect() };
    let used_for = |s: &Stamp| texts.unread.written.get(&s.path).or_else(|| read.get(&*s.path).copied()).map(|text| hash_of(text.as_bytes()));
    let mut seen = vec![];
    written.iter().chain(sources).for_each(|s| put_stamp(&mut seen, s));
    for s in fresh {
        let Some(used) = used_for(s) else { return };
        put_text(&mut seen, &s.path, used);
    }
    for (key, shown) in keys {
        let mut data = vec![shown.failed as u8];
        data.extend((shown.text.len() as u64).to_le_bytes());
        data.extend(shown.text.as_bytes());
        data.extend(&seen);
        store.put(key, &data);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dream_base::SourceFile;

    #[test]
    fn whatever_changes_the_answer_changes_the_key() {
        let key = |words: &str| {
            let args = words.split(' ').map(std::ffi::OsString::from);
            let Ok(crate::cli::Request::Run(o)) = crate::cli::parse(args) else { panic!("{words}") };
            build_key(&o, Path::new("a.dream"), Path::new("a")).unwrap()
        };
        let all = [
            "check a.dream", "check a.dream --leaks", "check a.dream --locked", "check a.dream --all", "check a.dream --no-assume", "check a.dream --no-assume=a", "check a.dream --no-assume=a,b",
            "check a.dream --library-path=/a", "check a.dream --rpath=/a", "check a.dream --library-path=/a --rpath=/b", "check a.dream --library-path=/a --library-path=/b",
            "build a.dream", "build a.dream --release", "build a.dream --release --small", "build a.dream --strip", "build a.dream --no-debug", "build a.dream -g",
        ];
        let keys: Vec<Hash128> = all.iter().map(|words| key(words)).collect();
        for (i, k) in keys.iter().enumerate() {
            assert!(!keys[..i].contains(k), "{}", all[i]);
        }
        assert!(key("check a.dream") == key("fix a.dream"));
        assert!(key("check a.dream") == key("check a.dream --time"));
    }

    const GRANULARITY: Duration = Duration::from_millis(20);

    #[test]
    fn a_build_is_current_until_something_it_looked_at_changes() {
        let dir = std::env::temp_dir().join(format!("dream-fingerprint-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let [source, absent, output] = ["source.dream", "absent.dream", "program"].map(|n| dir.join(n));
        let write = |path: &Path, text: &str| std::fs::write(path, text).unwrap();
        let id = Hash128(5, 6);
        let shown = Shown { failed: false, text: "two warnings".into() };
        let current_at = |now: Duration| {
            let store = Store::open(dir.join("store"), id);
            let (again, first, settled) = current(&store, id, now)?;
            assert_eq!((again, first), (shown.clone(), Some(Stamp::of(&output))));
            settled.iter().for_each(|data| store.put(id, data));
            store.commit().unwrap();
            Some(settled.is_some())
        };
        let current = || current_at(Duration::ZERO).is_some();
        let written = || std::fs::metadata(&source).unwrap().modified().unwrap().duration_since(std::time::SystemTime::UNIX_EPOCH).unwrap();
        let build = |after: Duration, used: &[(&Path, &str)]| {
            let files = used.iter().map(|(path, text)| SourceFile { path: path.into(), module: String::new(), text: (*text).into(), base: 1 }).collect::<Vec<_>>();
            let texts = SourceMap { files: files.into(), ..SourceMap::default() };
            let store = Store::open(dir.join("store"), id);
            let stamps = [&source, &absent].map(|p| Stamp::of(p));
            record(&store, [(id, &shown)].into_iter(), written() + after, &stamps, &[Stamp::of(&output)], &texts);
            store.commit().unwrap();
        };
        let changes: [&dyn Fn(); 5] = [&|| write(&source, "same"), &|| write(&source, "longer text"), &|| std::fs::remove_file(&source).unwrap(), &|| write(&absent, ""), &|| write(&output, "other")];
        for change in changes {
            let _ = std::fs::remove_dir_all(dir.join("store"));
            let _ = std::fs::remove_file(&absent);
            write(&source, "text");
            write(&output, "program");
            build(GRANULARITY / 2, &[]);
            assert!(!current(), "a source written just before the build could still change unnoticed");
            build(GRANULARITY / 2, &[(&source, "tex_")]);
            assert!(!current(), "the source was written again after it was read, and its times say nothing of it");
            build(GRANULARITY / 2, &[(&source, "text")]);
            assert!(current());
            let long_after = written() + Duration::from_secs(9);
            assert_eq!([current_at(written()), current_at(long_after), current_at(long_after)], [Some(false), Some(true), Some(false)]);
            write(&source, "next");
            assert!(!current());
            write(&source, "text");
            build(GRANULARITY * 2, &[]);
            assert!(current());
            std::thread::sleep(GRANULARITY);
            change();
            assert!(!current());
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
