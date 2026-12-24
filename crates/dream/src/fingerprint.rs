use crate::cli::{Command, Engine, Options};
use crate::diagnostics::{self, Shown};
use crate::process;
use crate::modules::{FileState, Stamp};
use dream_base::{Hash128, StableHasher};
use dream_store::{Kind, Store, key};
use std::ffi::OsStr;
use std::path::Path;
use std::time::Duration;

pub fn build_key(o: &Options, root: &Path, output: &Path) -> Option<Hash128> {
    let mut h = StableHasher::default();
    h.str(o.cpu.as_str()).str(o.target.name());
    h.u64(if o.command == Command::Fix { Command::Check } else { o.command } as u64).u64((o.engine == Engine::Optimizing) as u64).u64(o.strip as u64 | (o.fuzz as u64) << 1 | (o.orders as u64) << 2 | (o.small as u64) << 3 | (o.of_packages as u64) << 4).u64(o.debug_info.map_or(2, |d| d as u64));
    h.u64(o.check_all as u64).u64(o.check_proofs as u64).u64(o.accept_assume as u64 | (o.check_facts as u64) << 1).u64(diagnostics::style()).u64(crate::driver::returning(o) as u64);
    h.u64(o.no_assume.is_some() as u64).str(&o.no_assume.iter().flatten().map(|m| format!("{m},")).collect::<String>());
    for folder in o.library_path.iter().map(|p| p.as_os_str()).chain(o.rpath.iter().map(OsStr::new)) {
        h.bytes(folder.as_encoded_bytes());
    }
    for path in [std::env::current_dir().ok()?.as_path(), root, output] {
        h.bytes(path.as_os_str().as_encoded_bytes());
    }
    for name in ["DREAM_STD", "DREAM_SKIP_PASS"] {
        h.bytes(std::env::var_os(name).unwrap_or_default().as_encoded_bytes());
    }
    Some(key(Kind::Build, h.finish()))
}

fn put_stamp(out: &mut Vec<u8>, s: &Stamp) {
    let path = s.path.as_os_str().as_encoded_bytes();
    let words = match s.state {
        None => [0, 0, 0, 0, u64::MAX, 0],
        Some(FileState::Unreadable) => [1, 0, 0, 0, u64::MAX, 0],
        Some(FileState::Folder(h)) => [2, h.0, h.1, 0, u64::MAX, 0],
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

fn shown_if_unchanged(data: &[u8]) -> Option<Shown> {
    let (failed, data) = data.split_first()?;
    let (len, data) = data.split_at_checked(8)?;
    let (text, stamps) = data.split_at_checked(u64::from_le_bytes(len.try_into().unwrap()) as usize)?;
    unchanged(stamps)?.then(|| Shown { failed: *failed != 0, text: String::from_utf8_lossy(text).into_owned() })
}

fn unchanged(mut data: &[u8]) -> Option<bool> {
    while !data.is_empty() {
        let mut word = || {
            let (head, rest) = data.split_at_checked(8)?;
            data = rest;
            Some(u64::from_le_bytes(head.try_into().unwrap()))
        };
        let len = word()? as usize;
        let words = [word()?, word()?, word()?, word()?, word()?, word()?];
        let (path, rest) = data.split_at_checked(len)?;
        data = rest;
        let state = match words {
            [0, _, _, _, u64::MAX, _] => None,
            [1, _, _, _, u64::MAX, _] => Some(FileState::Unreadable),
            [_, a, b, _, u64::MAX, _] => Some(FileState::Folder(Hash128(a, b))),
            [seconds, nanos, changed, changed_nanos, size, inode] => Some(FileState::File { modified: (seconds as i64, nanos as i64), changed: (changed as i64, changed_nanos as i64), size, inode }),
        };
        if !(Stamp { path: process::path_from_bytes(path.to_vec()), state }).is_current() {
            return Some(false);
        }
    }
    Some(true)
}

pub fn current(store: &Store, key: Hash128) -> Option<Shown> {
    store.get(key).and_then(shown_if_unchanged)
}

pub fn record(store: &Store, key: Hash128, began: Duration, shown: &Shown, sources: &[Stamp], written: &[Stamp]) {
    if !sources.iter().all(|s| s.state.is_none_or(|f| f.is_settled(began))) {
        return;
    }
    let mut data = vec![shown.failed as u8];
    data.extend((shown.text.len() as u64).to_le_bytes());
    data.extend(shown.text.as_bytes());
    sources.iter().chain(written).for_each(|s| put_stamp(&mut data, s));
    store.put(key, &data);
}

#[cfg(test)]
mod tests {
    use super::*;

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
            Some(again) => {
                assert_eq!(again, shown);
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
