use crate::checksum::checksum;
use crate::image::{HUGE_PAGE, IS_LOADED, ORIGINAL, ZONE, Zone, begin, bytes_of, commit, memory, nonce, read, reserve, switch, within};
use crate::packed::{BLOCK, Block, Packer, WORDS, in_wide_steps, unpack};
use crate::par::{Aside, aside, par_for};
pub use crate::system::Restart;
use crate::system::{self, FAULTS_IN_THE_LIBRARY, FORKS, Facts, Faults, PAGE, Positioned, allow, boot, free_space, leave_at_once, map_over, prefer_huge_pages, wait_for, watch};
use crate::{Hash128, Mapping, tight};
use std::cell::UnsafeCell;
use std::fs::File;
use std::io::{Error, Result};
use std::path::{Path, PathBuf};
use std::ptr::null_mut;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU8, AtomicU64, AtomicUsize, Ordering};

const MAGIC: u64 = u64::from_le_bytes(*b"dreamsta");
const AT_ONCE: usize = (32 << 10) / BLOCK;
const NEIGHBORS: usize = 4 * AT_ONCE;
const BLOCKS_PER_TURN: usize = 32 * AT_ONCE;
const MOST_WRITERS: usize = 4;
const SPACE_LEFT_FREE: u64 = 1 << 30;
const EDITS: usize = 2;
const OF_WHICH: usize = size_of::<u64>();
const WORTH_NOTING: usize = 8;
const WORTH_JOINING: usize = 16;
const WORTH_SHARING: usize = 2;
pub const FRONT: &str = "front-";
const NEW: &str = "new";

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(C)]
struct Header {
    magic: u64,
    sum: u64,
    identity: Hash128,
    library: Hash128,
    key: Hash128,
    boot: Hash128,
    file: [u64; 2],
    root: usize,
    kept: usize,
    changed: usize,
    table: usize,
    near: usize,
    seed: u64,
    is_tight: u64,
    roots: Hash128,
    made: Hash128,
    front: Hash128,
    modes: Hash128,
    stamps: usize,
}
const NOTHING: Hash128 = Hash128(0, 0);
const NO_HEADER: Header = Header { magic: 0, sum: 0, identity: Hash128(0, 0), library: Hash128(0, 0), key: Hash128(0, 0), boot: Hash128(0, 0), file: [0; 2], root: 0, kept: 0, changed: 0, table: 0, near: 0, seed: 0, is_tight: 0, roots: NOTHING, made: NOTHING, front: NOTHING, modes: NOTHING, stamps: 0 };

const TIGHT: u16 = 1 << 15;
const FIRST_BLOCK: u64 = size_of::<Header>() as u64;
const _: () = assert!(FIRST_BLOCK.is_multiple_of(8));

struct Turn {
    first: usize,
    at: u64,
    lens: Vec<u16>,
    sums: Vec<u64>,
}

#[derive(Clone, Copy)]
struct Table {
    turns: usize,
    changed: usize,
    lens: usize,
    sums: usize,
}
impl Table {
    fn at(start: usize, kept: usize, changed: usize) -> Option<Table> {
        let count = kept.checked_add(changed).filter(|c| *c <= 2 * (ZONE / BLOCK))?;
        let of_changed = start.checked_add(count.div_ceil(BLOCKS_PER_TURN) * size_of::<u64>())?;
        let lens = of_changed.checked_add(changed * size_of::<u32>())?;
        Some(Table { turns: start, changed: of_changed, lens, sums: lens.checked_add(count * size_of::<u16>())? })
    }
}
fn numbers<const N: usize>(all: &[u8]) -> &[[u8; N]] {
    all.as_chunks::<N>().0
}

pub struct Belongs {
    pub identity: Hash128,
    pub library: Hash128,
    pub key: Hash128,
    pub modes: Hash128,
}

fn boot_identity() -> Hash128 {
    crate::StableHasher::default().bytes(&boot()).finish()
}
fn sum_of(packed: &[u8], seed: u64, target: u32) -> u64 {
    checksum(packed, seed ^ (target as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15))
}
fn slice_bytes<T: Copy>(x: &[T]) -> &[u8] {
    unsafe { std::slice::from_raw_parts(x.as_ptr().cast(), size_of_val(x)) }
}
fn bytes_in(block: &mut Block) -> &mut tight::Block {
    unsafe { &mut *block.as_mut_ptr().cast() }
}
fn room(len: u16) -> usize {
    if len & TIGHT == 0 { len as usize * size_of::<u32>() } else { (len ^ TIGHT) as usize }
}
fn header_sum(h: &Header, table: &[u8]) -> u64 {
    checksum(table, checksum(bytes_of(&Header { sum: 0, ..*h }), h.seed))
}

fn block_at(zone: Zone, block: usize) -> *mut Block {
    (zone.start() + block * BLOCK) as *mut Block
}

fn within_library(start: usize, len: usize) -> usize {
    len.min((Zone::Library.start() + Zone::Library.used()).next_multiple_of(PAGE) - start)
}
fn library_part(block: usize) -> &'static [u8] {
    let start = Zone::Library.start() + block * BLOCK;
    memory(start, BLOCK.min(Zone::Library.start() + Zone::Library.used() - start))
}
fn differ(block: &mut Block, original: &[u8], number: usize) {
    let original = original.get(number * BLOCK..).unwrap_or(&[]);
    differ_in(bytes_in(block), &original[..original.len().min(BLOCK)]);
}
fn differ_from(block: &mut Block, other: &Block) {
    differ_in(bytes_in(block), slice_bytes(other));
}
fn differ_in(bytes: &mut [u8], others: &[u8]) {
    in_wide_steps!(each_differs(bytes: &mut [u8], others: &[u8]))
}
#[inline(always)]
fn each_differs(bytes: &mut [u8], others: &[u8]) {
    bytes.iter_mut().zip(others).for_each(|(b, o)| *b ^= o);
}
fn an_empty_block() -> Box<Block> {
    Box::new([0; WORDS])
}

fn joined(changed: &[usize]) -> Vec<usize> {
    let mut all: Vec<usize> = Vec::with_capacity(changed.len());
    for &block in changed {
        let next = all.last().map(|last| last + 1).filter(|next| block - next <= WORTH_JOINING);
        all.extend(next.unwrap_or(block)..=block);
    }
    all
}

struct Layout {
    kept: usize,
    changed: Vec<usize>,
}
impl Layout {
    fn count(&self) -> usize {
        self.kept + self.changed.len()
    }
    fn address(&self, target: usize) -> usize {
        match target.checked_sub(self.kept) {
            None => block_at(Zone::Kept, target) as usize,
            Some(i) => block_at(Zone::Library, self.changed[i]) as usize,
        }
    }
    fn target(&self, at: usize) -> Option<usize> {
        let block = |z: Zone| at.wrapping_sub(z.start()) / BLOCK;
        let changed = || self.changed.binary_search(&block(Zone::Library)).ok().map(|i| self.kept + i);
        Some(block(Zone::Kept)).filter(|b| *b < self.kept).or_else(changed)
    }
    fn regions(&self) -> Vec<(usize, usize)> {
        let of_library = self.changed.chunk_by(|a, b| a + 1 == *b).map(|run| (block_at(Zone::Library, run[0]) as usize, run.len() * BLOCK));
        std::iter::once((Zone::Kept.start(), self.kept * BLOCK)).chain(of_library).collect()
    }
}

pub struct Written {
    near_at: u64,
    layout: Layout,
}

fn lists_of(count: usize) -> usize {
    (EDITS + 1) * count.div_ceil(8) + OF_WHICH
}

fn write_rest(file: &File, header: Header, table: u64, turns: &[Turn], changed: &[usize], stamps: &[u8]) -> Result<u64> {
    let mut list = vec![];
    turns.iter().for_each(|t| list.extend_from_slice(bytes_of(&t.at)));
    changed.iter().for_each(|b| list.extend_from_slice(bytes_of(&(*b as u32))));
    turns.iter().for_each(|t| list.extend_from_slice(slice_bytes(&t.lens)));
    turns.iter().for_each(|t| t.lens.iter().zip(&t.sums).filter(|(len, _)| **len != 0).for_each(|(_, sum)| list.extend_from_slice(bytes_of(sum))));
    let near = table + list.len() as u64;
    file.write_all_at(&list, table)?;
    let after = near + lists_of(header.kept + changed.len()) as u64;
    file.set_len(after)?;
    file.write_all_at(stamps, after)?;
    let m = Facts::of_file(file)?;
    let mut header = Header { sum: 0, stamps: stamps.len(), file: [m.device, m.inode], changed: changed.len(), table: table as usize, near: near as usize, ..header };
    header.sum = header_sum(&header, &list);
    file.write_all_at(bytes_of(&header), 0)?;
    Ok(near)
}

pub fn write_state(file: &File, belongs: &Belongs, roots: Hash128, root: usize, stamps: &[u8], front: Option<&Front>) -> Result<Written> {
    assert!(Zone::of(root as *const u8) == Zone::Kept, "the state is outside the image");
    within(Zone::System, || {
        let original = ORIGINAL.get().ok_or(Error::other("std was not read from an image"))?;
        let kept = Zone::Kept.used().div_ceil(BLOCK);
        if free_space(file)? < (kept * BLOCK) as u64 + SPACE_LEFT_FREE {
            return Err(Error::other("the disk is almost full"));
        }
        let mut pages: Vec<usize> = original.changed_pages(Zone::Library.start(), Zone::Library.used() / PAGE)?.iter().map(|p| *p as usize * PAGE / BLOCK).collect();
        pages.dedup();
        let changed = joined(&pages);
        let seed = nonce().0;
        let (next, end) = (AtomicUsize::new(0), AtomicU64::new(FIRST_BLOCK));
        let count = kept + changed.len();
        let write = || -> Result<Vec<Turn>> {
            let (mut packer, mut packed, mut turns, mut differs, mut spare) = (Packer::default(), vec![], vec![], an_empty_block(), an_empty_block());
            loop {
                let first = next.fetch_add(BLOCKS_PER_TURN, Ordering::Relaxed);
                if first >= count {
                    return Ok(turns);
                }
                packed.clear();
                let targets = first..count.min(first + BLOCKS_PER_TURN);
                let mut turn = Turn { first, at: 0, lens: Vec::with_capacity(targets.len()), sums: Vec::with_capacity(targets.len()) };
                for target in targets {
                    let block = match target.checked_sub(kept) {
                        None => {
                            let now = unsafe { &*block_at(Zone::Kept, target) };
                            match front.filter(|f| f.has(target)) {
                                None => now,
                                Some(f) if f.packed.unpack(target, &mut spare) => {
                                    differs.copy_from_slice(now);
                                    differ_from(&mut differs, &spare);
                                    &differs
                                }
                                Some(_) => return Err(damaged()),
                            }
                        }
                        Some(i) => {
                            let now = library_part(changed[i]);
                            differs.fill(0);
                            bytes_in(&mut differs)[..now.len()].copy_from_slice(now);
                            differ(&mut differs, original.bytes(), changed[i]);
                            &differs
                        }
                    };
                    let start = packed.len();
                    packer.pack(block, &mut packed);
                    turn.lens.push((packed.len() - start) as u16);
                    turn.sums.push(sum_of(slice_bytes(&packed[start..]), seed, target as u32));
                }
                turn.at = end.fetch_add(size_of_val(&packed[..]) as u64, Ordering::Relaxed);
                file.write_all_at(slice_bytes(&packed), turn.at)?;
                turns.push(turn);
            }
        };
        let writers = (crate::par::threads() / 2).clamp(1, MOST_WRITERS);
        let parts = std::thread::scope(|s| {
            let others: Vec<_> = (1..writers).map_while(|_| crate::stack::start_in(s, std::thread::Builder::new(), write).ok()).collect();
            let mine = write();
            others.into_iter().map(|o| o.join().unwrap_or_else(|_| Err(Error::other("a writer failed")))).chain([mine]).collect::<Result<Vec<_>>>()
        })?;
        let mut turns: Vec<Turn> = parts.into_iter().flatten().collect();
        turns.sort_unstable_by_key(|t| t.first);
        let header = Header { magic: MAGIC, identity: belongs.identity, library: belongs.library, key: belongs.key, boot: boot_identity(), root, kept, seed, roots, made: nonce(), front: front.map_or(NOTHING, |f| f.name), modes: belongs.modes, ..NO_HEADER };
        let near = write_rest(file, header, end.into_inner(), &turns, &changed, stamps)?;
        Ok(Written { near_at: near, layout: Layout { kept, changed } })
    })
}

struct Seen {
    layout: Layout,
    blocks: Vec<AtomicBool>,
}
static SEEN: AtomicPtr<Seen> = AtomicPtr::new(null_mut());

pub(crate) fn on_forbidden(at: usize) -> bool {
    let Some(seen) = (unsafe { SEEN.load(Ordering::Acquire).as_ref() }) else { return false };
    let Some(target) = seen.layout.target(at) else { return false };
    seen.blocks[target].store(true, Ordering::Relaxed);
    let start = seen.layout.address(target);
    allow(start, if target < seen.layout.kept { BLOCK } else { within_library(start, BLOCK) })
}

impl Written {
    pub fn note_what_is_near(self, file: &File, edits: [impl FnOnce(); EDITS]) {
        let count = self.layout.count();
        let regions: Vec<(usize, usize)> = within(Zone::System, || self.layout.regions().iter().enumerate().map(|(i, r)| (r.0, if i == 0 { r.1 } else { within_library(r.0, r.1) })).collect());
        let seen: &'static Seen = within(Zone::System, || Box::leak(Box::new(Seen { layout: self.layout, blocks: (0..count).map(|_| AtomicBool::new(false)).collect() })));
        SEEN.store(std::ptr::from_ref(seen).cast_mut(), Ordering::Release);
        if watch(&regions) {
            IS_LOADED.store(true, Ordering::Relaxed);
            switch(Zone::Scratch);
            let mut children = within(Zone::System, || Vec::with_capacity(EDITS));
            for (i, edit) in edits.into_iter().enumerate() {
                let child = if FORKS && i + 1 < EDITS { crate::par::fork() } else { 0 };
                if child != 0 {
                    children.extend(Some(child).filter(|c| *c > 0));
                    continue;
                }
                if FORKS || i == 0 {
                    edit();
                }
                let mut near = vec![0u8; count.div_ceil(8)];
                seen.blocks.iter().enumerate().filter(|(_, s)| s.load(Ordering::Relaxed)).for_each(|(b, _)| near[b / 8] |= 1 << (b % 8));
                let _ = file.write_all_at(&near, self.near_at + (i * near.len()) as u64);
                if FORKS && i + 1 < EDITS {
                    leave_at_once(0);
                }
            }
            children.into_iter().for_each(wait_for);
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Form {
    Fast,
    Tight,
}

pub fn begins_alike(file: &File, belongs: &Belongs, roots: Hash128) -> bool {
    read(file, 0, NO_HEADER).is_ok_and(|h: Header| h.magic == MAGIC && (h.identity, h.library, h.key, h.roots) == (belongs.identity, belongs.library, belongs.key, roots))
}

pub fn is_of_this_boot(file: &File) -> bool {
    read(file, 0, NO_HEADER).is_ok_and(|h: Header| h.magic == MAGIC && h.boot == boot_identity())
}

pub fn form_of(file: &File) -> Option<Form> {
    let h: Header = read(file, 0, NO_HEADER).ok().filter(|h: &Header| h.magic == MAGIC)?;
    Some(if h.is_tight == 0 { Form::Fast } else { Form::Tight })
}

pub fn reads_in_parts() -> bool {
    FORKS && Faults::within(&[]).is_some()
}

fn written_again(from: &Packed, to: &File, header: Header, changed: &[usize], is_there: impl Fn(usize) -> bool, may_be_slow: impl Fn(usize) -> bool, after: (&[u8], &[u8]), goes_on: &dyn Fn() -> bool) -> Result<()> {
    let (mut packer, mut words, mut out, mut end, mut turns) = (tight::Packer::default(), an_empty_block(), vec![], FIRST_BLOCK, vec![]);
    let seed = nonce().0;
    let count = header.kept + changed.len();
    for first in (0..count).step_by(BLOCKS_PER_TURN) {
        if !goes_on() {
            return Err(Error::other("another build needs the machine"));
        }
        out.clear();
        let mut turn = Turn { first, at: end, lens: vec![], sums: vec![] };
        for target in first..count.min(first + BLOCKS_PER_TURN) {
            let start = out.len();
            let (now, mut len) = if is_there(target) { (from.bytes(target).ok_or_else(damaged)?, from.places[target].len) } else { (&[][..], 0) };
            if may_be_slow(target) && !now.is_empty() && len & TIGHT == 0 {
                if !from.unpack(target, &mut words) {
                    return Err(damaged());
                }
                packer.pack(bytes_in(&mut words), &mut out);
                len = (out.len() - start) as u16 | TIGHT;
            }
            if out.len() == start || out.len() - start >= now.len() {
                out.truncate(start);
                out.extend_from_slice(now);
                len = if now.is_empty() { 0 } else { from.places[target].len };
            }
            turn.lens.push(len);
            turn.sums.push(sum_of(&out[start..], seed, target as u32));
            out.resize(out.len().next_multiple_of(size_of::<u32>()), 0);
        }
        to.write_all_at(&out, end)?;
        end += out.len() as u64;
        turns.push(turn);
    }
    let (lists, stamps) = after;
    let near_at = write_rest(to, Header { seed, ..header }, end, &turns, changed, stamps)?;
    to.write_all_at(lists, near_at)
}

fn damaged() -> Error {
    Error::other("the state is damaged")
}

pub struct Near(Vec<Vec<u8>>);
impl Near {
    fn of(lists: &[u8], count: usize) -> Near {
        let (tried_out, lately) = lists.split_at(EDITS * count.div_ceil(8));
        Near(tried_out.chunks(tried_out.len() / EDITS).chain([&lately[OF_WHICH..]]).map(<[u8]>::to_vec).collect())
    }
    fn is_known(&self) -> bool {
        self.0[..EDITS].iter().all(|n| n.iter().any(|b| *b != 0))
    }
    fn has(&self, target: usize) -> bool {
        self.0.iter().any(|near| near.get(target / 8).is_some_and(|b| b >> (target % 8) & 1 != 0))
    }
}

pub fn write_tighter(from: &File, to: &File, belongs: &Belongs, goes_on: impl Fn() -> bool) -> Result<Near> {
    within(Zone::System, || {
        let Opened { packed, header, changed } = Opened::of(from, belongs)?;
        let after = packed.file[header.near..].split_at(lists_of(packed.places.len()));
        let near = Near::of(after.0, packed.places.len());
        if !near.is_known() {
            return Err(Error::other("nobody knows what an edit reads"));
        }
        written_again(&packed, to, Header { is_tight: 1, ..header }, &changed, |_| true, |target| !near.has(target), after, &goes_on)?;
        Ok(near)
    })
}

pub struct Front {
    packed: Packed,
    name: Hash128,
    header: Header,
}
impl Front {
    pub fn path(folder: &Path, name: Hash128) -> PathBuf {
        folder.join(format!("{FRONT}{:016x}", name.0))
    }
    fn open(folder: &Path, state: &Header) -> Result<Option<Front>> {
        if state.front == NOTHING {
            return Ok(None);
        }
        Front::of(&File::open(Front::path(folder, state.front))?, state).map(Some)
    }
    fn of(file: &File, state: &Header) -> Result<Front> {
        let Opened { packed, header, .. } = Opened::of(file, &Belongs { identity: state.identity, library: state.library, key: state.front, modes: NOTHING })?;
        Ok(Front { packed, name: state.front, header })
    }
    fn has(&self, target: usize) -> bool {
        self.packed.places.get(target).is_some_and(|p| p.len != 0)
    }
}

pub struct Source {
    opened: Opened,
    front: Option<Front>,
    path: PathBuf,
}
static SOURCE: OnceLock<Source> = OnceLock::new();
static RESTART: AtomicPtr<Restart> = AtomicPtr::new(null_mut());

pub fn is_of_another_mode(file: &File, belongs: &Belongs, least: usize) -> Option<Vec<u8>> {
    let h: Header = read(file, 0, NO_HEADER).ok()?;
    let is_one = belongs.modes != NOTHING && (h.magic, h.identity, h.library, h.modes) == (MAGIC, belongs.identity, belongs.library, belongs.modes) && h.boot == boot_identity() && h.kept * BLOCK >= least;
    let size = Facts::of_file(file).ok()?.size as usize;
    let mut stamps = vec![0; Some(h.stamps).filter(|len| is_one && *len <= size)?];
    file.read_exact_at(&mut stamps, (size - h.stamps) as u64).ok()?;
    Some(stamps)
}

pub fn front_of(file: &File) -> Option<Hash128> {
    read(file, 0, NO_HEADER).ok().filter(|h: &Header| h.magic == MAGIC && h.front != NOTHING).map(|h| h.front)
}

pub fn go_on_from(file: &File, path: &Path, belongs: &Belongs, restart: Restart) -> Result<usize> {
    let header: Header = read(file, 0, NO_HEADER)?;
    let folder = path.parent().unwrap_or(Path::new(""));
    let opened = Opened::of(file, &Belongs { identity: belongs.identity, library: belongs.library, key: header.key, modes: belongs.modes })?;
    let front = Front::open(folder, &header)?;
    let layout = Layout { kept: header.kept, changed: opened.changed_blocks()? };
    let source = SOURCE.get_or_init(|| Source { opened, front, path: path.to_owned() });
    if !begin() {
        return Err(Error::other("the zones are taken"));
    }
    let end = Zone::Kept.start() + header.kept * BLOCK;
    Zone::Kept.end().store(end, Ordering::SeqCst);
    let is_there = commit(Zone::Kept, end) && layout.regions()[1..].iter().all(|(start, len)| map_over(*start, *len).is_ok());
    let original = ORIGINAL.get().filter(|_| is_there).map(|o| o.bytes());
    let Some(original) = original else { restart.now() };
    within(Zone::System, || {
        par_for(layout.count(), 16, |target| {
            let into = unsafe { &mut *(layout.address(target) as *mut Block) };
            if !source.unpack(target, into) {
                restart.now();
            }
            if let Some(i) = target.checked_sub(layout.kept) {
                differ(into, original, layout.changed[i]);
            }
        });
        RESTART.store(Box::into_raw(Box::new(restart)), Ordering::Release);
    });
    Ok(header.root)
}

pub fn goes_on_apart() {
    RESTART.store(null_mut(), Ordering::Release);
}

impl Source {
    fn unpack(&self, target: usize, into: &mut Block) -> bool {
        let mut is_whole = false;
        with_buffer(|_, spare| is_whole = put_together(&self.opened.packed, self.front.as_ref(), target, into, spare));
        is_whole
    }
    fn what_is_alike(&self) -> Result<Vec<bool>> {
        let (mut packer, mut before, mut out) = (Packer::default(), an_empty_block(), vec![]);
        let mut size_of = |block: &Block| {
            out.clear();
            packer.pack(block, &mut out);
            out.len()
        };
        let count = self.opened.header.kept.min(Zone::Kept.used().div_ceil(BLOCK));
        let alike = |target: usize| {
            if !self.unpack(target, &mut before) {
                return Err(damaged());
            }
            let now = unsafe { &*block_at(Zone::Kept, target) };
            if *before == *now || before.iter().all(|w| *w == 0) {
                return Ok(before.iter().any(|w| *w != 0));
            }
            differ_from(&mut before, now);
            Ok(size_of(&before) * WORTH_SHARING < size_of(now))
        };
        (0..count).map(alike).collect()
    }
}

pub fn write_front() -> Option<Front> {
    let source = SOURCE.get()?;
    let header = &source.opened.header;
    let folder = source.path.parent()?;
    within(Zone::System, || {
        if source.front.is_some() {
            return Front::open(folder, header).ok()?;
        }
        let alike = source.what_is_alike().ok()?;
        let name = nonce();
        let of_state = Header { front: name, ..*header };
        let path = Front::path(folder, name);
        let beside = path.with_extension(NEW);
        let write = || {
            let file = system::own_files().read(true).write(true).create_new(true).open(&beside)?;
            let header = Header { magic: MAGIC, identity: header.identity, library: header.library, key: name, boot: header.boot, kept: alike.len(), is_tight: header.is_tight, made: name, ..NO_HEADER };
            written_again(&source.opened.packed, &file, header, &[], |target| alike[target], |_| false, (&[], &[]), &|| true)?;
            std::fs::rename(&beside, &path)?;
            Front::of(&file, &of_state)
        };
        write().map_err(|_| std::fs::remove_file(&beside)).ok()
    })
}

pub fn leave_out_of_the_other(front: &Front, near: Option<&Near>) -> Result<()> {
    let Some(source) = SOURCE.get().filter(|s| s.front.is_none()) else { return Ok(()) };
    within(Zone::System, || {
        let is_there = || File::open(&source.path).and_then(|f| Ok((read(&f, 0, NO_HEADER)?, f))).ok().filter(|(h, _)| h.made == source.opened.header.made && h.front == NOTHING);
        let folder = source.path.parent().unwrap_or(Path::new(""));
        if let Some(near) = near.filter(|_| front.header.is_tight == 0) {
            put_in_place(&Front::path(folder, front.name), |to| written_again(&front.packed, to, Header { is_tight: 1, ..front.header }, &[], |_| true, |target| !near.has(target), (&[], &[]), &|| true), || true)?;
        }
        let Some((header, file)) = is_there() else { return Ok(()) };
        let Opened { packed, header, changed } = Opened::of(&file, &Belongs { identity: header.identity, library: header.library, key: header.key, modes: header.modes })?;
        let after = packed.file[header.near..].split_at(lists_of(packed.places.len()));
        let of_it = Near::of(after.0, packed.places.len());
        let may_be_slow = |target: usize| near.is_some() && of_it.is_known() && !of_it.has(target);
        let is_tight = u64::from(header.is_tight != 0 || near.is_some() && of_it.is_known());
        put_in_place(&source.path, |to| written_again(&packed, to, Header { front: front.name, is_tight, ..header }, &changed, |target| target >= header.kept || !front.has(target), may_be_slow, after, &|| true), || is_there().is_some())
    })
}

fn put_in_place(path: &Path, write: impl FnOnce(&File) -> Result<()>, is_wanted: impl FnOnce() -> bool) -> Result<()> {
    let beside = path.with_extension(NEW);
    let _ = std::fs::remove_file(&beside);
    let done = system::own_files().read(true).write(true).create_new(true).open(&beside).and_then(|to| write(&to)).and_then(|()| if is_wanted() { std::fs::rename(&beside, path) } else { Err(Error::other("another state took the place")) });
    if done.is_err() {
        let _ = std::fs::remove_file(&beside);
    }
    done
}

const COLD: u8 = 0;
const BUSY: u8 = 1;
const READY: u8 = 2;

#[derive(Clone, Copy)]
struct Place {
    at: usize,
    len: u16,
    sum: u64,
}

struct Packed {
    file: Mapping,
    places: Vec<Place>,
    seed: u64,
}
impl Packed {
    fn bytes(&self, target: usize) -> Option<&[u8]> {
        let p = self.places.get(target)?;
        self.file.get(p.at..p.at + room(p.len)).filter(|b| b.is_empty() || sum_of(b, self.seed, target as u32) == p.sum)
    }
    fn unpack(&self, target: usize, into: &mut Block) -> bool {
        let Some(bytes) = self.bytes(target) else { return false };
        if self.places[target].len & TIGHT != 0 {
            return tight::unpack(bytes, bytes_in(into));
        }
        let words = bytes.as_ptr().cast::<u32>();
        words.is_aligned() && unpack(unsafe { std::slice::from_raw_parts(words, bytes.len() / size_of::<u32>()) }, into)
    }
}

struct Opened {
    packed: Packed,
    header: Header,
    changed: Vec<usize>,
}
impl Opened {
    fn of(file: &File, belongs: &Belongs) -> Result<Opened> {
        let h: Header = read(file, 0, NO_HEADER)?;
        let m = Facts::of_file(file)?;
        let same = h.magic == MAGIC && h.identity == belongs.identity && h.library == belongs.library && h.key == belongs.key && h.file == [m.device, m.inode];
        if !same || h.boot != boot_identity() {
            return Err(Error::other("the state belongs to another build"));
        }
        let count = h.kept.saturating_add(h.changed);
        let table = Table::at(h.table, h.kept, h.changed).filter(|t| h.kept <= ZONE / BLOCK && t.sums <= h.near);
        let Some(table) = table.filter(|_| count <= 2 * (ZONE / BLOCK) && h.near.saturating_add(lists_of(count)).saturating_add(h.stamps) as u64 == m.size) else {
            return Err(damaged());
        };
        let file = Mapping::lazy(file, m.size as usize)?;
        if header_sum(&h, &file[h.table..h.near]) != h.sum {
            return Err(damaged());
        }
        let changed = numbers(&file[table.changed..table.lens]).iter().map(|b| u32::from_ne_bytes(*b) as usize).collect();
        let (lens, sums) = (numbers(&file[table.lens..table.sums]), numbers(&file[table.sums..h.near]));
        if lens.iter().filter(|len| **len != [0; 2]).count() * size_of::<u64>() != h.near - table.sums {
            return Err(damaged());
        }
        let mut sums = sums.iter().map(|sum| u64::from_ne_bytes(*sum));
        let mut places = Vec::with_capacity(count);
        for (turn, lens) in numbers(&file[table.turns..table.changed]).iter().zip(lens.chunks(BLOCKS_PER_TURN)) {
            let mut at = u64::from_ne_bytes(*turn) as usize;
            for len in lens {
                let len = u16::from_ne_bytes(*len);
                let sum = if len == 0 { 0 } else { sums.next().ok_or_else(damaged)? };
                places.push(Place { at, len, sum });
                at = at.saturating_add(room(len).next_multiple_of(size_of::<u32>()));
            }
        }
        Ok(Opened { packed: Packed { file, places, seed: h.seed }, header: h, changed })
    }
    fn changed_blocks(&self) -> Result<Vec<usize>> {
        let of_library = Zone::Library.used().div_ceil(BLOCK);
        let is_right = self.changed.is_sorted_by(|a, b| a < b) && self.changed.last().is_none_or(|b| *b < of_library);
        if is_right { Ok(self.changed.clone()) } else { Err(damaged()) }
    }
}

fn put_together(own: &Packed, front: Option<&Front>, target: usize, into: &mut Block, spare: &mut Block) -> bool {
    match front.filter(|f| f.has(target)) {
        None => own.unpack(target, into),
        Some(front) if own.places[target].len == 0 => front.packed.unpack(target, into),
        Some(front) => {
            let is_whole = front.packed.unpack(target, into) && own.unpack(target, spare);
            differ_from(into, spare);
            is_whole
        }
    }
}

struct Loaded {
    packed: Packed,
    front: Option<Front>,
    original: &'static [u8],
    layout: Layout,
    ready: Vec<AtomicU8>,
    missed: Vec<AtomicBool>,
    near_items: Vec<u8>,
    lately: Vec<u8>,
    lately_of: u64,
    lately_at: u64,
    of_file: [u64; 2],
    faults: Option<Faults>,
    restart: Restart,
}

static LOADED: AtomicPtr<Loaded> = AtomicPtr::new(null_mut());

const BUFFERS: usize = 64;
struct Buffer {
    taken: AtomicBool,
    blocks: UnsafeCell<[Block; AT_ONCE + 1]>,
}
unsafe impl Sync for Buffer {}
static BUFFER: [Buffer; BUFFERS] = [const { Buffer { taken: AtomicBool::new(false), blocks: UnsafeCell::new([[0; WORDS]; AT_ONCE + 1]) } }; BUFFERS];

fn with_buffer(run: impl FnOnce(&mut [Block], &mut Block)) {
    let free = |b: &&Buffer| b.taken.compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed).is_ok();
    let buffer = loop {
        match BUFFER.iter().find(free) {
            Some(b) => break b,
            None => std::hint::spin_loop(),
        }
    };
    let [blocks @ .., spare] = unsafe { &mut *buffer.blocks.get() };
    run(blocks, spare);
    buffer.taken.store(false, Ordering::Release);
}

fn is_among(near: &[u8], block: usize) -> bool {
    near[block / 8] >> (block % 8) & 1 != 0
}

impl Loaded {
    fn unpack(&self, target: usize, into: &mut Block, spare: &mut Block) {
        if !put_together(&self.packed, self.front.as_ref(), target, into, spare) {
            self.restart.now();
        }
        if let Some(i) = target.checked_sub(self.layout.kept) {
            differ(into, self.original, self.layout.changed[i]);
        }
    }
    fn claim(&self, block: usize) -> bool {
        self.ready[block].compare_exchange(COLD, BUSY, Ordering::Acquire, Ordering::Acquire).is_ok()
    }
    fn install(&self, first: usize, blocks: &[Block]) {
        let done = self.faults.as_ref().is_some_and(|f| f.fill(self.layout.address(first) as *mut u8, slice_bytes(blocks)));
        if !done {
            self.restart.now();
        }
        self.ready[first..first + blocks.len()].iter().for_each(|r| r.store(READY, Ordering::Release));
    }
    fn fill(&self, block: usize) {
        if self.ready[block].load(Ordering::Acquire) == COLD {
            let is_cheap = |b: usize| (self.packed.places[b].len | self.front.as_ref().and_then(|f| f.packed.places.get(b)).map_or(0, |p| p.len)) & TIGHT == 0;
            with_buffer(|buffer, spare| self.fill_some(block / AT_ONCE * AT_ONCE, |b| b == block || is_cheap(b), buffer, spare));
        }
        self.wait_for(block);
    }
    fn wait_for(&self, block: usize) {
        while self.ready[block].load(Ordering::Acquire) != READY {
            std::hint::spin_loop();
        }
    }
    fn fill_some(&self, first: usize, is_wanted: impl Fn(usize) -> bool, buffer: &mut [Block], spare: &mut Block) {
        let (mut start, mut len) = (first, 0);
        for block in (first..self.layout.count().min(first + buffer.len())).filter(|b| is_wanted(*b)) {
            if !self.claim(block) {
                continue;
            }
            if len > 0 && self.layout.address(block) != self.layout.address(start) + len * BLOCK {
                self.install(start, &buffer[..len]);
                len = 0;
            }
            if len == 0 {
                start = block;
            }
            self.unpack(block, &mut buffer[len], spare);
            len += 1;
        }
        if len > 0 {
            self.install(start, &buffer[..len]);
        }
    }
    fn groups(&self, near: &[u8]) -> Vec<usize> {
        const { assert!(NEIGHBORS.is_multiple_of(8)) };
        near.chunks(NEIGHBORS / 8).enumerate().filter(|(_, near)| near.iter().any(|n| *n != 0)).map(|(i, _)| i * NEIGHBORS).collect()
    }
    fn fill_near(&self, near: &[u8]) {
        let firsts = self.groups(near);
        par_for(firsts.len(), 4, |i| self.fill_neighbors(firsts[i], |b| is_among(near, b)));
    }
    fn fill_near_beside(&'static self, near: Vec<u8>) {
        if crate::par::threads() == 1 {
            return self.fill_near(&near);
        }
        let firsts = self.groups(&near);
        if let Some(beside) = aside(firsts.len(), move |i| self.fill_neighbors(firsts[i], |b| is_among(&near, b))) {
            std::mem::forget(beside);
        }
    }
    fn fill_neighbors(&self, first: usize, is_near: impl Fn(usize) -> bool) {
        let mut buffer: Box<[Block; NEIGHBORS + 1]> = unsafe { Box::new_zeroed().assume_init() };
        let [blocks @ .., spare] = &mut *buffer;
        self.fill_some(first, is_near, blocks, spare);
    }
}

pub(crate) fn on_fault(at: usize) -> bool {
    let Some(loaded) = (unsafe { LOADED.load(Ordering::Acquire).as_ref() }) else { return false };
    for file in [Some(&loaded.packed), loaded.front.as_ref().map(|f| &f.packed)].into_iter().flatten().map(|p| &p.file) {
        if (file.as_ptr() as usize..file.as_ptr() as usize + file.len()).contains(&at) {
            loaded.restart.now();
        }
    }
    let target = loaded.layout.target(at);
    if let Some(target) = target {
        if loaded.ready[target].load(Ordering::Acquire) == COLD {
            loaded.missed[target].store(true, Ordering::Relaxed);
        }
        loaded.fill(target);
    }
    target.is_some()
}

pub fn expect_what_was_missed(of: u64) {
    if let Some(loaded) = unsafe { LOADED.load(Ordering::Acquire).as_ref() }.filter(|l| l.faults.is_some() && l.lately_of == of) {
        loaded.fill_near_beside(loaded.lately.clone());
    }
}

pub fn note_what_was_missed(state: &Path, of: u64) {
    let Some(loaded) = (unsafe { LOADED.load(Ordering::Acquire).as_ref() }) else { return };
    let missed = || loaded.missed.iter().enumerate().filter(|(_, m)| m.load(Ordering::Relaxed)).map(|(b, _)| b);
    if missed().count() < WORTH_NOTING {
        return;
    }
    let mut lately = if loaded.lately_of == of { loaded.lately.clone() } else { vec![0u8; loaded.lately.len()] };
    missed().for_each(|b| lately[b / 8] |= 1 << (b % 8));
    let list = [&of.to_le_bytes()[..], &lately].concat();
    if let Ok(file) = File::options().write(true).open(state)
        && Facts::of_file(&file).is_ok_and(|m| [m.device, m.inode] == loaded.of_file)
    {
        let _ = file.write_all_at(&list, loaded.lately_at);
    }
}

pub fn expect_other_items() {
    if let Some(loaded) = unsafe { LOADED.load(Ordering::Acquire).as_ref() }.filter(|l| l.faults.is_some()) {
        loaded.fill_near(&loaded.near_items);
    }
}

#[must_use]
pub fn expect_everything() -> Option<Aside> {
    let loaded: &'static Loaded = unsafe { LOADED.load(Ordering::Acquire).as_ref() }.filter(|l| l.faults.is_some())?;
    aside(loaded.layout.count().div_ceil(NEIGHBORS), |i| loaded.fill_neighbors(i * NEIGHBORS, |_| true))
}

pub fn load_the_rest() {
    if let Some(loaded) = unsafe { LOADED.load(Ordering::Acquire).as_ref() }.filter(|l| l.faults.is_some()) {
        loaded.fill_near(&vec![0xff; loaded.layout.count().div_ceil(8)]);
        (0..loaded.ready.len()).for_each(|b| loaded.wait_for(b));
        if !Faults::hand_down(&loaded.layout.regions()) {
            loaded.restart.now();
        }
    }
}

pub fn start_over_if_loaded() {
    if let Some(loaded) = unsafe { LOADED.load(Ordering::Acquire).as_ref() } {
        loaded.restart.now();
    }
    if let Some(restart) = unsafe { RESTART.load(Ordering::Acquire).as_ref() } {
        restart.now();
    }
}

pub fn load_state(file: &File, folder: &Path, belongs: &Belongs, lazily: bool, restart: Restart) -> Result<usize> {
    let opened = Opened::of(file, belongs)?;
    let changed = opened.changed_blocks()?;
    let Opened { packed, header: h, .. } = opened;
    let front = Front::open(folder, &h)?;
    let count = packed.places.len();
    let of_a_list = count.div_ceil(8);
    let (tried_out, lately) = packed.file[h.near..].split_at(EDITS * of_a_list);
    let (near, near_items) = tried_out.split_at(of_a_list);
    let (lately_of, lately) = lately[..OF_WHICH + of_a_list].split_first_chunk().ok_or(damaged())?;
    let (near, near_items, lately, lately_of) = (near.to_vec(), near_items.to_vec(), lately.to_vec(), u64::from_le_bytes(*lately_of));
    let len = h.kept * BLOCK;
    Zone::Kept.end().store(Zone::Kept.start(), Ordering::SeqCst);
    reserve(Zone::Kept, len.next_multiple_of(HUGE_PAGE))?;
    reserve(Zone::Scratch, ZONE)?;
    let original = ORIGINAL.get().ok_or(Error::other("std was not read from an image"))?.bytes();
    let layout = Layout { kept: h.kept, changed };
    let regions = layout.regions();
    for (start, len) in &regions[1..] {
        if map_over(*start, *len).is_err() {
            restart.now();
        }
    }
    let faults = if lazily { Faults::within(&regions) } else { None };
    let is_lazy = faults.is_some();
    let watched = if is_lazy { count } else { 0 };
    let ready = (0..watched).map(|_| AtomicU8::new(COLD)).collect();
    let missed = (0..watched).map(|_| AtomicBool::new(false)).collect();
    let lately_at = (h.near + EDITS * of_a_list) as u64;
    let loaded: &'static Loaded = Box::leak(Box::new(Loaded { packed, front, original, layout, ready, missed, near_items, lately, lately_of, lately_at, of_file: h.file, faults, restart }));
    LOADED.store(std::ptr::from_ref(loaded).cast_mut(), Ordering::Release);
    if is_lazy {
        if !FAULTS_IN_THE_LIBRARY {
            par_for(count - loaded.layout.kept, 4, |i| loaded.fill(loaded.layout.kept + i));
        }
        loaded.fill_near_beside(near);
    } else {
        prefer_huge_pages(Zone::Kept.start(), len);
        if !system::commit(Zone::Kept.start(), len) {
            loaded.restart.now();
        }
        par_for(count, 16, |target| with_buffer(|_, spare| loaded.unpack(target, unsafe { &mut *(loaded.layout.address(target) as *mut Block) }, spare)));
    }
    prefer_huge_pages(Zone::Scratch.start(), ZONE);
    Zone::Scratch.end().store(Zone::Scratch.start() + PAGE, Ordering::SeqCst);
    IS_LOADED.store(true, Ordering::Relaxed);
    switch(Zone::Scratch);
    Ok(h.root)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_lies_close_together_is_one_region() {
        let near = 3 + WORTH_JOINING + 1;
        assert_eq!(joined(&[1, 3, near]), (1..=near).collect::<Vec<_>>());
        assert_eq!(joined(&[1, 3, near + 1]), [1, 2, 3, near + 1]);
        assert!(joined(&[]).is_empty());
        let layout = Layout { kept: 2, changed: joined(&[0, 5, 100]) };
        assert_eq!(layout.regions().iter().map(|r| r.1 / BLOCK).collect::<Vec<_>>(), [2, 6, 1]);
        assert!((0..layout.count()).all(|t| layout.target(layout.address(t)) == Some(t)));
    }
}
