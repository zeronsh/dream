use crate::file::{self, Commit, HEADER_SIZE, Segment};
use dream_base::system::{Facts, Positioned, is_own, lock_for_writers, make_own_folder, new_own_file};
use dream_base::{FxHashSet, Hash128, Mapping};
use std::fs::{File, OpenOptions};
use std::io::{ErrorKind, IoSlice, Result, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, SystemTime};

const SHARDS: usize = 16;
const DEFAULT_LIMIT: u64 = 256 << 20;
const BLOCK: usize = 256 << 10;
const NEW_SEGMENT_SHARE: u64 = 2;
const MOST_OF_OTHERS: u64 = 64 << 20;
const KEPT_UNUSED: Duration = Duration::from_secs(30 * 24 * 60 * 60);
const WRITTEN_WITHIN: Duration = Duration::from_secs(60 * 60);
const UNFINISHED: &str = "new";

struct Snapshot {
    file: File,
    data: Mapping,
    commit: Commit,
    segments: Vec<Segment>,
}

impl Snapshot {
    fn open(path: &Path, identity: Hash128) -> Option<Snapshot> {
        Snapshot::load(OpenOptions::new().read(true).write(true).open(path).ok()?, identity)
    }
    fn load(file: File, identity: Hash128) -> Option<Snapshot> {
        let commit = Snapshot::latest_commit(&file, identity)?;
        let data = Mapping::lazy(&file, commit.end as usize).ok()?;
        let mut segments = vec![];
        let mut at = commit.root;
        while at != 0 {
            let segment = Segment::open(&data, at)?;
            at = segment.previous;
            segments.push(segment);
        }
        Some(Snapshot { file, data, commit, segments })
    }
    fn latest_commit(file: &File, identity: Hash128) -> Option<Commit> {
        let mut header = [0; 192];
        file.read_exact_at(&mut header, 0).ok()?;
        let len_after_header = file.metadata().ok()?.len();
        Commit::latest(&header, len_after_header, identity)
    }
    fn find(&self, key: Hash128) -> Option<u64> {
        self.segments.iter().find_map(|s| s.find(&self.data, key))
    }
}

fn is_at(file: &File, path: &Path) -> bool {
    matches!((Facts::of_file(file), Facts::of(path)), (Ok(a), Ok(b)) if (a.device, a.inode) == (b.device, b.inode))
}

#[derive(Default)]
struct Pending {
    blocks: Vec<Vec<u8>>,
    size: u64,
    entries: Vec<(Hash128, u64)>,
    keys: FxHashSet<Hash128>,
}

pub struct Store {
    path: PathBuf,
    identity: Hash128,
    limit: u64,
    new_file: fn(&Path) -> Result<File>,
    snapshot: Option<Snapshot>,
    used: Vec<AtomicU64>,
    pending: [Mutex<Pending>; SHARDS],
}

impl Store {
    pub fn open(path: impl Into<PathBuf>, identity: Hash128) -> Store {
        Store::with_limit(path, identity, DEFAULT_LIMIT)
    }

    pub fn with_limit(path: impl Into<PathBuf>, identity: Hash128, limit: u64) -> Store {
        let path = path.into();
        let snapshot = Snapshot::open(&path, identity);
        let tracked = snapshot.as_ref().map_or(0, |s| if s.commit.end > limit / 2 { s.commit.end } else { 0 });
        let used = (0..tracked.div_ceil(file::ALIGN * 64)).map(|_| AtomicU64::new(0)).collect();
        Store { path, identity, limit, new_file: |path| File::create(path), snapshot, used, pending: Default::default() }
    }

    pub fn of_user(folder: &Path, identity: Hash128) -> Option<Store> {
        let path = folder.join(format!("{identity:?}"));
        let found = Store::open(&path, identity);
        let found = if found.is_own() {
            found
        } else {
            begin(folder, &path, identity).ok()?;
            Some(Store::open(path, identity)).filter(Store::is_own)?
        };
        Some(Store { new_file: new_own_file, ..found })
    }
    fn is_own(&self) -> bool {
        self.snapshot.as_ref().is_some_and(|s| is_own(&s.file))
    }

    pub fn get(&self, key: Hash128) -> Option<&[u8]> {
        let s = self.snapshot.as_ref()?;
        let at = s.find(key)?;
        let unit = at / file::ALIGN;
        if let Some(word) = self.used.get(unit as usize / 64) {
            word.fetch_or(1 << (unit % 64), Ordering::Relaxed);
        }
        file::record(&s.data, at, key)
    }

    pub fn put(&self, key: Hash128, payload: &[u8]) {
        let mut p = self.pending[key.1 as usize % SHARDS].lock().unwrap();
        if p.keys.insert(key) {
            let needed = file::record_size(payload.len());
            if p.blocks.last().is_none_or(|b| b.capacity() - b.len() < needed as usize) {
                p.blocks.push(Vec::with_capacity(BLOCK.max(needed as usize)));
            }
            let at = p.size;
            p.size += needed;
            file::append_record(p.blocks.last_mut().expect("a block was just added"), key, payload);
            p.entries.push((key, at));
        }
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    pub fn size(&self) -> u64 {
        self.snapshot.as_ref().map_or(0, |s| s.commit.end)
    }

    pub fn commit(self) -> Result<()> {
        let Store { path, identity, limit, new_file, snapshot, used, pending } = self;
        let pending = pending.map(|p| p.into_inner().unwrap());
        if pending.iter().all(|p| p.entries.is_empty()) {
            return Ok(());
        }
        let file = match &snapshot {
            Some(s) => s.file.try_clone()?,
            None => match OpenOptions::new().read(true).write(true).open(&path) {
                Ok(file) => file,
                Err(e) if matches!(e.kind(), ErrorKind::NotFound | ErrorKind::PermissionDenied) => return replace(&path, new_file, identity, None, &[], &pending, limit),
                Err(e) => return Err(e),
            },
        };
        lock_for_writers(&file)?;
        if !is_at(&file, &path) {
            return Ok(());
        }
        let latest = Snapshot::latest_commit(&file, identity);
        let current = match snapshot.filter(|s| latest == Some(s.commit)) {
            Some(unchanged) => unchanged,
            None => match Snapshot::load(file.try_clone()?, identity) {
                Some(newer) => newer,
                None => return replace(&path, new_file, identity, None, &[], &pending, limit),
            },
        };
        let added: u64 = pending.iter().map(|p| p.size).sum();
        if current.commit.end + added > limit.max(current.commit.floor * 2) {
            return replace(&path, new_file, identity, Some(&current), &used, &pending, limit);
        }
        append(&current, &pending)
    }
}

fn lay_out(pending: &[Pending], start: u64) -> (Vec<&[u8]>, Vec<(u64, u64)>, u64) {
    let mut blocks = vec![];
    let mut entries = vec![];
    let mut at = start;
    for p in pending {
        blocks.extend(p.blocks.iter().map(|b| &b[..]));
        entries.extend(p.entries.iter().map(|(k, offset)| (k.0, at + offset)));
        at += p.size;
    }
    (blocks, entries, at)
}

fn write_blocks(mut file: &File, start: u64, blocks: &[&[u8]]) -> Result<()> {
    file.seek(SeekFrom::Start(start))?;
    let mut slices: Vec<IoSlice> = blocks.iter().map(|b| IoSlice::new(b)).collect();
    let mut left = &mut slices[..];
    while !left.is_empty() {
        let written = file.write_vectored(left)?;
        if written == 0 {
            return Err(ErrorKind::WriteZero.into());
        }
        IoSlice::advance_slices(&mut left, written);
    }
    Ok(())
}

fn append(current: &Snapshot, pending: &[Pending]) -> Result<()> {
    let start = current.commit.end.next_multiple_of(file::ALIGN);
    let (blocks, mut entries, records_end) = lay_out(pending, start);
    let mut previous = current.commit.root;
    for s in &current.segments {
        if s.count > entries.len() as u64 * NEW_SEGMENT_SHARE {
            break;
        }
        entries.extend(s.entries(&current.data));
        previous = s.previous;
    }
    let mut index = vec![];
    Segment::append(&mut index, previous, &entries);
    write_blocks(&current.file, start, &blocks)?;
    current.file.write_all_at(&index, records_end)?;
    let commit = Commit { sequence: current.commit.sequence + 1, end: records_end + index.len() as u64, root: records_end, floor: current.commit.floor };
    current.file.write_all_at(&commit.encode(), commit.slot())
}

fn begin(folder: &Path, path: &Path, identity: Hash128) -> Result<()> {
    make_own_folder(folder)?;
    sweep(folder, path);
    if Store::open(path, identity).is_own() {
        return Ok(());
    }
    let mut empty = vec![];
    Segment::append(&mut empty, 0, &[]);
    let end = HEADER_SIZE + empty.len() as u64;
    let header = file::new_header(identity, Commit { sequence: 1, end, root: HEADER_SIZE, floor: end });
    let temporary = unfinished(path);
    write_blocks(&new_own_file(&temporary)?, 0, &[&header, &empty])?;
    if std::fs::hard_link(&temporary, path).is_ok() || Store::open(path, identity).is_own() { std::fs::remove_file(&temporary) } else { std::fs::rename(&temporary, path) }
}

fn sweep(folder: &Path, own: &Path) {
    let unused = |modified: SystemTime| modified.elapsed().unwrap_or_default();
    let mut others: Vec<(Duration, u64, PathBuf)> = std::fs::read_dir(folder).into_iter().flatten().flatten().filter(|e| e.path() != own).filter_map(|e| {
        let m = e.metadata().ok().filter(|m| m.is_file())?;
        Some((unused(m.modified().ok()?), m.len(), e.path()))
    }).collect();
    others.sort_unstable();
    let mut size = 0;
    for (unused, len, path) in others {
        size += len;
        if unused > KEPT_UNUSED || size > MOST_OF_OTHERS || path.extension().is_some_and(|e| e == UNFINISHED) && unused > WRITTEN_WITHIN {
            let _ = std::fs::remove_file(path);
        }
    }
}

fn unfinished(path: &Path) -> PathBuf {
    static BEGUN: AtomicU64 = AtomicU64::new(0);
    path.with_extension(format!("{}-{}.{UNFINISHED}", std::process::id(), BEGUN.fetch_add(1, Ordering::Relaxed)))
}

fn replace(path: &Path, new_file: fn(&Path) -> Result<File>, identity: Hash128, old: Option<&Snapshot>, used: &[AtomicU64], pending: &[Pending], limit: u64) -> Result<()> {
    let (mut blocks, mut entries, kept_start) = lay_out(pending, HEADER_SIZE);
    let mut fresh: FxHashSet<Hash128> = pending.iter().flat_map(|p| p.keys.iter().copied()).collect();
    let mut kept = vec![];
    if let Some(old) = old {
        let was_used = |at: u64| {
            let unit = at / file::ALIGN;
            used.get(unit as usize / 64).is_some_and(|w| w.load(Ordering::Relaxed) >> (unit % 64) & 1 != 0)
        };
        let mut seen: FxHashSet<u64> = FxHashSet::default();
        let newest = old.segments.iter().flat_map(|s| s.entries(&old.data)).filter(|(tag, _)| seen.insert(*tag));
        let mut offsets: Vec<(bool, u64)> = newest.map(|(_, at)| (was_used(at), at)).collect();
        offsets.sort_unstable_by(|a, b| b.cmp(a));
        for (kept_always, at) in offsets {
            let Some(key) = file::record_key(&old.data, at) else { continue };
            let Some(payload) = file::record(&old.data, at, key) else { continue };
            if !kept_always && kept_start + kept.len() as u64 + file::record_size(payload.len()) > limit / 2 {
                break;
            }
            if fresh.insert(key) {
                entries.push((key.0, kept_start + kept.len() as u64));
                file::append_record(&mut kept, key, payload);
            }
        }
    }
    let root = kept_start + kept.len() as u64;
    Segment::append(&mut kept, 0, &entries);
    let end = kept_start + kept.len() as u64;
    let header = file::new_header(identity, Commit { sequence: 1, end, root, floor: end });
    blocks.insert(0, &header);
    blocks.push(&kept);
    if let Some(dir) = path.parent() {
        std::fs::create_dir_all(dir)?;
    }
    let temporary = unfinished(path);
    write_blocks(&new_file(&temporary)?, 0, &blocks)?;
    std::fs::rename(&temporary, path)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dream_base::StableHasher;

    fn key(i: u64) -> Hash128 {
        let mut h = StableHasher::default();
        h.u64(i);
        h.finish()
    }
    fn payload(i: u64) -> Vec<u8> {
        (0..i * 37 % 500).map(|j| (i * 31 + j) as u8).collect()
    }
    struct Dir(PathBuf);
    impl Dir {
        fn new(name: &str) -> Dir {
            let dir = std::env::temp_dir().join(format!("dream-store-{name}-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&dir);
            Dir(dir)
        }
        fn open(&self) -> Store {
            Store::open(self.0.join("store"), Hash128(1, 2))
        }
    }
    impl Drop for Dir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn keeps_records_across_many_commits() {
        let dir = Dir::new("commits");
        let mut next = 0;
        for size in [1, 1000, 1, 1, 2, 300, 5, 1, 1, 1, 4000, 1] {
            let s = dir.open();
            assert!((0..next).all(|i| s.get(key(i)) == Some(&payload(i)[..])));
            assert_eq!(s.get(key(next)), None);
            (next..next + size).for_each(|i| s.put(key(i), &payload(i)));
            next += size;
            s.commit().unwrap();
        }
        let s = dir.open();
        assert!((0..next).all(|i| s.get(key(i)) == Some(&payload(i)[..])));
        assert!(s.snapshot.as_ref().unwrap().segments.len() < 6);
    }

    #[test]
    fn the_last_record_of_a_key_is_the_one_that_is_found() {
        for (name, limit) in [("again", DEFAULT_LIMIT), ("again-in-little-room", 24 << 10)] {
            let dir = Dir::new(name);
            let open = || Store::with_limit(dir.0.join("store"), Hash128(1, 2), limit);
            let mut last = [None; 40];
            for round in 0..600u64 {
                let s = open();
                for k in 0..40 {
                    let found = s.get(key(k)).map(|b| u64::from_le_bytes(b.try_into().unwrap()));
                    assert!(found == last[k as usize] || found.is_none() && limit < DEFAULT_LIMIT, "round {round}: key {k} is {found:?} and not {:?}", last[k as usize]);
                }
                for k in [round * 7 % 40, round * 11 % 40, round % 3] {
                    s.put(key(k), &round.to_le_bytes());
                    last[k as usize] = Some(round);
                }
                s.commit().unwrap();
            }
        }
    }

    #[test]
    fn concurrent_writers_lose_nothing_once_the_file_exists() {
        let dir = Dir::new("concurrent");
        let s = dir.open();
        s.put(key(u64::MAX), b"first");
        s.commit().unwrap();
        std::thread::scope(|scope| {
            for t in 0..8 {
                let dir = &dir;
                scope.spawn(move || {
                    for round in 0..20 {
                        let s = dir.open();
                        let i = t * 100 + round;
                        s.put(key(i), &payload(i));
                        s.commit().unwrap();
                    }
                });
            }
        });
        let s = dir.open();
        assert!((0..8).all(|t| (0..20).all(|r| s.get(key(t * 100 + r)) == Some(&payload(t * 100 + r)[..]))));
    }

    #[test]
    fn a_writer_that_saw_no_file_keeps_what_others_wrote_since() {
        let dir = Dir::new("late");
        let late = dir.open();
        let early = dir.open();
        early.put(key(1), b"early");
        early.commit().unwrap();
        late.put(key(2), b"late");
        late.commit().unwrap();
        let s = dir.open();
        assert_eq!(s.get(key(1)), Some(&b"early"[..]));
        assert_eq!(s.get(key(2)), Some(&b"late"[..]));
    }

    #[test]
    fn a_torn_write_falls_back_to_the_previous_commit() {
        let dir = Dir::new("torn");
        for i in 0..2 {
            let s = dir.open();
            s.put(key(i), &payload(i + 5));
            s.commit().unwrap();
        }
        let path = dir.0.join("store");
        let intact = std::fs::read(&path).unwrap();
        for damaged in [vec![0u8; 40], vec![0xff; 40]] {
            let mut bytes = intact.clone();
            bytes[64..104].copy_from_slice(&damaged);
            std::fs::write(&path, &bytes).unwrap();
            assert_eq!(dir.open().get(key(0)), Some(&payload(5)[..]));
            assert_eq!(dir.open().get(key(1)), None);
        }
        for cut in [0, 10, 4096, intact.len() - 1] {
            std::fs::write(&path, &intact[..cut]).unwrap();
            let s = dir.open();
            assert_eq!(s.get(key(1)), None);
            s.put(key(9), b"works again");
            s.commit().unwrap();
            assert_eq!(dir.open().get(key(9)), Some(&b"works again"[..]));
        }
        for at in (4096..intact.len()).step_by(3) {
            let mut bytes = intact.clone();
            bytes[at] ^= 0x40;
            std::fs::write(&path, &bytes).unwrap();
            let s = dir.open();
            for i in 0..2 {
                assert!(s.get(key(i)).is_none_or(|p| p == payload(i + 5)));
            }
        }
    }

    #[test]
    fn another_compiler_starts_afresh() {
        let dir = Dir::new("identity");
        let s = dir.open();
        s.put(key(1), b"old");
        s.commit().unwrap();
        let s = Store::open(dir.0.join("store"), Hash128(1, 3));
        assert_eq!(s.get(key(1)), None);
        s.put(key(1), b"new");
        s.commit().unwrap();
        assert_eq!(Store::open(dir.0.join("store"), Hash128(1, 3)).get(key(1)), Some(&b"new"[..]));
    }

    #[test]
    fn stays_within_its_size_and_keeps_what_is_used() {
        let dir = Dir::new("collect");
        let limit = 200_000;
        for round in 0..200 {
            let s = Store::with_limit(dir.0.join("store"), Hash128(1, 2), limit);
            if round > 0 {
                assert_eq!(s.get(key(7)), Some(&b"always used"[..]), "round {round}");
            }
            s.put(key(7), b"always used");
            s.put(key(1000 + round), &[round as u8; 5000]);
            s.commit().unwrap();
            assert!(std::fs::metadata(dir.0.join("store")).unwrap().len() <= limit + 6000);
        }
        let s = Store::with_limit(dir.0.join("store"), Hash128(1, 2), limit);
        assert_eq!(s.get(key(1199)), Some(&[199u8; 5000][..]));
        assert_eq!(s.get(key(1000)), None);
    }

    #[test]
    fn many_begin_the_store_of_a_user_at_once() {
        for round in 0..20 {
            let dir = Dir::new(&format!("begin{round}"));
            std::thread::scope(|scope| {
                for t in 0..8 {
                    let dir = &dir;
                    scope.spawn(move || {
                        let s = Store::of_user(&dir.0, Hash128(1, 2)).unwrap();
                        s.put(key(t), &payload(t));
                        s.commit().unwrap();
                    });
                }
            });
            let s = Store::of_user(&dir.0, Hash128(1, 2)).unwrap();
            assert!((0..8).all(|t| s.get(key(t)) == Some(&payload(t)[..])));
            assert_eq!(std::fs::read_dir(&dir.0).unwrap().count(), 1);
        }
    }

    #[test]
    fn a_store_is_read_while_another_one_writes() {
        let dir = Dir::new("while_written");
        let of_user = || Store::of_user(&dir.0, Hash128(1, 2)).unwrap();
        let s = of_user();
        s.put(key(1), &payload(1));
        s.commit().unwrap();
        let writes = OpenOptions::new().read(true).write(true).open(of_user().path()).unwrap();
        lock_for_writers(&writes).unwrap();
        assert_eq!(of_user().get(key(1)), Some(&payload(1)[..]));
        let another = OpenOptions::new().read(true).write(true).open(of_user().path()).unwrap();
        let has_ended = std::sync::atomic::AtomicBool::new(false);
        std::thread::scope(|scope| {
            scope.spawn(|| {
                lock_for_writers(&another).unwrap();
                assert!(has_ended.load(Ordering::SeqCst), "two write at once");
            });
            std::thread::sleep(Duration::from_millis(50));
            has_ended.store(true, Ordering::SeqCst);
            drop(writes);
        });
    }

    #[test]
    fn compilers_of_a_user_keep_what_they_know_side_by_side() {
        let dir = Dir::new("compilers");
        let of = |compiler: u64| Store::of_user(&dir.0, Hash128(1, compiler)).unwrap();
        for compiler in 0..3 {
            let s = of(compiler);
            assert_eq!(s.get(key(1)), None);
            s.put(key(1), &payload(compiler + 5));
            s.commit().unwrap();
        }
        assert!((0..3).all(|c| of(c).get(key(1)) == Some(&payload(c + 5)[..])));
        let long_ago = SystemTime::now() - KEPT_UNUSED - WRITTEN_WITHIN;
        let age = |path: &Path| File::options().write(true).open(path).unwrap().set_modified(long_ago).unwrap();
        age(of(1).path());
        std::fs::write(dir.0.join("1.new"), "left by a build that was stopped").unwrap();
        age(&dir.0.join("1.new"));
        std::fs::write(dir.0.join("2.new"), "still being written").unwrap();
        of(3);
        let mut left: Vec<PathBuf> = std::fs::read_dir(&dir.0).unwrap().map(|e| e.unwrap().path()).collect();
        left.sort_unstable();
        let mut expected = vec![of(0).path().to_owned(), of(2).path().to_owned(), of(3).path().to_owned(), dir.0.join("2.new")];
        expected.sort_unstable();
        assert_eq!(left, expected);
    }

    #[test]
    #[cfg(unix)]
    fn what_others_may_write_is_not_believed() {
        use std::os::unix::fs::PermissionsExt;
        let dir = Dir::new("others");
        let of_user = || Store::of_user(&dir.0, Hash128(1, 2)).unwrap();
        let s = of_user();
        s.put(key(1), b"own");
        let path = s.path().to_owned();
        s.commit().unwrap();
        let mode = |path: &Path| std::fs::metadata(path).unwrap().permissions().mode() & 0o777;
        assert_eq!((mode(&path), mode(&dir.0)), (0o600, 0o700));
        assert_eq!(of_user().get(key(1)), Some(&b"own"[..]));
        std::fs::set_permissions(&path, PermissionsExt::from_mode(0o666)).unwrap();
        let s = of_user();
        assert_eq!(s.get(key(1)), None);
        s.put(key(2), b"after");
        s.commit().unwrap();
        assert_eq!(mode(&path), 0o600);
        assert_eq!(of_user().get(key(2)), Some(&b"after"[..]));
    }
}
