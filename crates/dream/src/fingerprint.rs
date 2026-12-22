use crate::cli::{Engine, Options};
use crate::diagnostics::{self, Shown};
use crate::modules::{FileState, Stamp};
use dream_base::{Hash128, StableHasher};
use dream_store::{Kind, Store, key};
use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;
use std::time::{Duration, SystemTime};

const TIMESTAMP_GRANULARITY: Duration = Duration::from_millis(20);

pub fn build_key(o: &Options, root: &Path, output: &Path) -> Option<Hash128> {
    let mut h = StableHasher::default();
    h.str(o.cpu.as_str()).str(o.target.name());
    h.u64(o.command as u64).u64((o.engine == Engine::Optimizing) as u64).u64(o.strip as u64).u64(o.debug_info.map_or(2, |d| d as u64));
    h.u64(o.check_all as u64).u64(o.check_proofs as u64).u64(o.accept_assume as u64 | (o.check_facts as u64) << 1).u64(diagnostics::style());
    for path in [std::env::current_dir().ok()?.as_path(), root, output] {
        h.bytes(path.as_os_str().as_bytes());
    }
    for name in ["DREAM_STD", "DREAM_SKIP_PASS"] {
        h.bytes(std::env::var_os(name).unwrap_or_default().as_bytes());
    }
    Some(key(Kind::Build, h.finish()))
}

fn put_stamp(out: &mut Vec<u8>, s: &Stamp) {
    let path = s.path.as_os_str().as_bytes();
    let words = match s.state {
        None => [0, 0, u64::MAX, 0],
        Some(FileState::Unreadable) => [1, 0, u64::MAX, 0],
        Some(FileState::Folder(h)) => [2, h.0, u64::MAX, h.1],
        Some(FileState::File { modified, size, inode }) => [modified.0 as u64, modified.1 as u64, size, inode],
    };
    out.extend((path.len() as u64).to_le_bytes());
    out.extend(words.map(u64::to_le_bytes).concat());
    out.extend(path);
}

fn shown_if_unchanged(data: &[u8]) -> Option<Shown> {
    let (warnings, data) = data.split_at_checked(8)?;
    let (len, data) = data.split_at_checked(8)?;
    let word = |bytes: &[u8]| u64::from_le_bytes(bytes.try_into().unwrap()) as usize;
    let (text, stamps) = data.split_at_checked(word(len))?;
    unchanged(stamps)?.then(|| Shown { warnings: word(warnings), text: String::from_utf8_lossy(text).into_owned() })
}

fn unchanged(mut data: &[u8]) -> Option<bool> {
    while !data.is_empty() {
        let mut word = || {
            let (head, rest) = data.split_at_checked(8)?;
            data = rest;
            Some(u64::from_le_bytes(head.try_into().unwrap()))
        };
        let len = word()? as usize;
        let words = [word()?, word()?, word()?, word()?];
        let (path, rest) = data.split_at_checked(len)?;
        data = rest;
        let state = match words {
            [0, _, u64::MAX, _] => None,
            [1, _, u64::MAX, _] => Some(FileState::Unreadable),
            [_, a, u64::MAX, b] => Some(FileState::Folder(Hash128(a, b))),
            [seconds, nanos, size, inode] => Some(FileState::File { modified: (seconds as i64, nanos as i64), size, inode }),
        };
        if !(Stamp { path: OsStr::from_bytes(path).into(), state }).is_current() {
            return Some(false);
        }
    }
    Some(true)
}

pub fn current(store: &Store, key: Hash128) -> Option<Shown> {
    store.get(key).and_then(shown_if_unchanged)
}

pub fn record(store: &Store, key: Hash128, shown: &Shown, sources: &[Stamp], written: &[Stamp]) {
    record_at(SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).unwrap_or_default(), store, key, shown, sources, written);
}

fn record_at(now: Duration, store: &Store, key: Hash128, shown: &Shown, sources: &[Stamp], written: &[Stamp]) {
    let settled = |s: &Stamp| s.state.and_then(FileState::modified).is_none_or(|m| Duration::new(m.0.max(0) as u64, m.1 as u32) + TIMESTAMP_GRANULARITY < now);
    if !sources.iter().all(settled) {
        return;
    }
    let mut data = [shown.warnings as u64, shown.text.len() as u64].map(u64::to_le_bytes).concat();
    data.extend(shown.text.as_bytes());
    sources.iter().chain(written).for_each(|s| put_stamp(&mut data, s));
    store.put(key, &data);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_build_is_current_until_something_it_looked_at_changes() {
        let dir = std::env::temp_dir().join(format!("dream-fingerprint-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let [source, absent, output] = ["source.dream", "absent.dream", "program"].map(|n| dir.join(n));
        let write = |path: &Path, text: &str| std::fs::write(path, text).unwrap();
        let id = Hash128(5, 6);
        let shown = Shown { warnings: 2, text: "two warnings".into() };
        let current = || match current(&Store::open(dir.join("store"), id), id) {
            Some(again) => {
                assert_eq!(again, shown);
                true
            }
            None => false,
        };
        let written = || FileState::of(&source).and_then(FileState::modified).map(|m| Duration::new(m.0 as u64, m.1 as u32)).unwrap();
        let build = |after: Duration| {
            let store = Store::open(dir.join("store"), id);
            let stamps = [&source, &absent].map(|p| Stamp::of(p));
            record_at(written() + after, &store, id, &shown, &stamps, &[Stamp::of(&output)]);
            store.commit().unwrap();
        };
        let changes: [&dyn Fn(); 5] = [&|| write(&source, "same"), &|| write(&source, "longer text"), &|| std::fs::remove_file(&source).unwrap(), &|| write(&absent, ""), &|| write(&output, "other")];
        for change in changes {
            let _ = std::fs::remove_dir_all(dir.join("store"));
            let _ = std::fs::remove_file(&absent);
            write(&source, "text");
            write(&output, "program");
            build(TIMESTAMP_GRANULARITY / 2);
            assert!(!current(), "a source written just before the build could still change unnoticed");
            build(TIMESTAMP_GRANULARITY * 2);
            assert!(current());
            std::thread::sleep(TIMESTAMP_GRANULARITY);
            change();
            assert!(!current());
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
