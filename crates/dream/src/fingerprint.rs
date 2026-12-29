use crate::cli::{Command, Engine, Options};
use crate::diagnostics::{self, Shown};
use crate::process;
use crate::modules::{FileState, Stamp};
use dream_base::{Hash128, StrongHasher};
use dream_obj::Target;
use dream_store::{Kind, Store, key};
use std::ffi::OsStr;
use std::path::Path;
use std::time::Duration;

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

fn take_stamp(data: &mut &[u8]) -> Option<Stamp> {
    let mut word = || {
        let (head, rest) = data.split_at_checked(8)?;
        *data = rest;
        Some(u64::from_le_bytes(head.try_into().unwrap()))
    };
    let len = word()? as usize;
    let words = [word()?, word()?, word()?, word()?, word()?, word()?];
    let (path, rest) = data.split_at_checked(len)?;
    *data = rest;
    let state = match words {
        [0, _, _, _, u64::MAX, _] => None,
        [1, _, _, _, u64::MAX, _] => Some(FileState::Unreadable),
        [2, a, b, _, u64::MAX, _] => Some(FileState::Folder(Hash128(a, b))),
        [_, a, b, _, u64::MAX, _] => Some(FileState::Modules(Hash128(a, b))),
        [seconds, nanos, changed, changed_nanos, size, inode] => Some(FileState::File { modified: (seconds as i64, nanos as i64), changed: (changed as i64, changed_nanos as i64), size, inode }),
    };
    Some(Stamp { path: process::path_from_bytes(path.to_vec()), state })
}

fn first(mut stamps: &[u8]) -> Option<Stamp> {
    take_stamp(&mut stamps)
}

fn unchanged(mut data: &[u8]) -> Option<bool> {
    while !data.is_empty() {
        if !take_stamp(&mut data)?.is_current() {
            return Some(false);
        }
    }
    Some(true)
}

pub fn current(store: &Store, key: Hash128) -> Option<(Shown, Option<Stamp>)> {
    store.get(key).and_then(shown_if_unchanged)
}

pub fn record(store: &Store, key: Hash128, began: Duration, shown: &Shown, sources: &[Stamp], written: &[Stamp]) {
    if !sources.iter().all(|s| s.state.is_none_or(|f| f.is_settled(began))) {
        return;
    }
    let mut data = vec![shown.failed as u8];
    data.extend((shown.text.len() as u64).to_le_bytes());
    data.extend(shown.text.as_bytes());
    written.iter().chain(sources).for_each(|s| put_stamp(&mut data, s));
    store.put(key, &data);
}

#[cfg(test)]
mod tests {
    use super::*;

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
        let current = || match current(&Store::open(dir.join("store"), id), id) {
            Some((again, first)) => {
                assert_eq!((again, first), (shown.clone(), Some(Stamp::of(&output))));
                true
            }
            None => false,
        };
        let written = || std::fs::metadata(&source).unwrap().modified().unwrap().duration_since(std::time::SystemTime::UNIX_EPOCH).unwrap();
        let build = |after: Duration| {
            let store = Store::open(dir.join("store"), id);
            let stamps = [&source, &absent].map(|p| Stamp::of(p));
            record(&store, id, written() + after, &shown, &stamps, &[Stamp::of(&output)]);
            store.commit().unwrap();
        };
        let changes: [&dyn Fn(); 5] = [&|| write(&source, "same"), &|| write(&source, "longer text"), &|| std::fs::remove_file(&source).unwrap(), &|| write(&absent, ""), &|| write(&output, "other")];
        for change in changes {
            let _ = std::fs::remove_dir_all(dir.join("store"));
            let _ = std::fs::remove_file(&absent);
            write(&source, "text");
            write(&output, "program");
            build(GRANULARITY / 2);
            assert!(!current(), "a source written just before the build could still change unnoticed");
            build(GRANULARITY * 2);
            assert!(current());
            std::thread::sleep(GRANULARITY);
            change();
            assert!(!current());
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
