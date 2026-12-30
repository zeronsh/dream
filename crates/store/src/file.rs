use dream_base::Hash128;
use dream_base::hash::hash_bytes_seeded;

pub const HEADER_SIZE: u64 = 4096;
pub const ALIGN: u64 = 16;
pub const RECORD_HEADER: usize = 32;
const MAGIC: u64 = u64::from_le_bytes(*b"dreamst1");
const SLOT_SIZE: usize = 64;
const FIRST_SLOT: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Commit {
    pub sequence: u64,
    pub end: u64,
    pub root: u64,
    pub floor: u64,
}

fn word(b: &[u8], at: usize) -> Option<u64> {
    Some(u64::from_le_bytes(b.get(at..at + 8)?.try_into().ok()?))
}

impl Commit {
    pub fn slot(&self) -> u64 {
        FIRST_SLOT as u64 + self.sequence % 2 * SLOT_SIZE as u64
    }
    pub fn encode(&self) -> [u8; 40] {
        let mut out = [0; 40];
        for (i, v) in [self.sequence, self.end, self.root, self.floor].into_iter().enumerate() {
            out[i * 8..][..8].copy_from_slice(&v.to_le_bytes());
        }
        let check = hash_bytes_seeded(&out[..32], MAGIC);
        out[32..].copy_from_slice(&check.to_le_bytes());
        out
    }
    fn decode(b: &[u8], len: u64) -> Option<Commit> {
        let commit = Commit { sequence: word(b, 0)?, end: word(b, 8)?, root: word(b, 16)?, floor: word(b, 24)? };
        let valid = word(b, 32)? == hash_bytes_seeded(&b[..32], MAGIC) && (HEADER_SIZE..=len).contains(&commit.end) && commit.root < commit.end;
        valid.then_some(commit)
    }
    pub fn latest(header: &[u8], len: u64, identity: Hash128) -> Option<Commit> {
        if word(header, 0)? != MAGIC || word(header, 8)? != identity.0 || word(header, 16)? != identity.1 {
            return None;
        }
        [0, 1].into_iter().filter_map(|i| Commit::decode(header.get(FIRST_SLOT + i * SLOT_SIZE..)?, len)).max_by_key(|c| c.sequence)
    }
}

pub fn new_header(identity: Hash128, commit: Commit) -> Vec<u8> {
    let mut out = vec![0; HEADER_SIZE as usize];
    out[0..8].copy_from_slice(&MAGIC.to_le_bytes());
    out[8..16].copy_from_slice(&identity.0.to_le_bytes());
    out[16..24].copy_from_slice(&identity.1.to_le_bytes());
    let slot = commit.slot() as usize;
    out[slot..slot + 40].copy_from_slice(&commit.encode());
    out
}

fn checksum(key: Hash128, payload: &[u8]) -> u64 {
    hash_bytes_seeded(payload, key.0 ^ key.1.rotate_left(32))
}

pub fn append_record(out: &mut Vec<u8>, key: Hash128, payload: &[u8]) {
    debug_assert_eq!(out.len() as u64 % ALIGN, 0);
    out.extend(key.0.to_le_bytes());
    out.extend(key.1.to_le_bytes());
    out.extend((payload.len() as u64).to_le_bytes());
    out.extend(checksum(key, payload).to_le_bytes());
    out.extend(payload);
    out.resize(out.len().next_multiple_of(ALIGN as usize), 0);
}

pub fn record_size(payload: usize) -> u64 {
    (RECORD_HEADER + payload).next_multiple_of(ALIGN as usize) as u64
}

pub fn record_key(data: &[u8], at: u64) -> Option<Hash128> {
    Some(Hash128(word(data, at as usize)?, word(data, at as usize + 8)?))
}

pub fn record(data: &[u8], at: u64, key: Hash128) -> Option<&[u8]> {
    if record_key(data, at)? != key {
        return None;
    }
    let at = at as usize;
    let len = usize::try_from(word(data, at + 16)?).ok()?;
    let start = at + RECORD_HEADER;
    let payload = data.get(start..start.checked_add(len)?)?;
    (word(data, at + 24)? == checksum(key, payload)).then_some(payload)
}

const SEGMENT_HEADER: usize = 32;
const ENTRY: usize = 16;

#[derive(Clone, Copy)]
pub struct Segment {
    at: usize,
    pub count: u64,
    mask: u64,
    pub previous: u64,
}

impl Segment {
    pub fn open(data: &[u8], at: u64) -> Option<Segment> {
        let at = at as usize;
        let (previous, count, slots, check) = (word(data, at)?, word(data, at + 8)?, word(data, at + 16)?, word(data, at + 24)?);
        let sound = check == Self::check(previous, count, slots) && slots.is_power_of_two() && count < slots && previous < at as u64;
        let end = at.checked_add(SEGMENT_HEADER)?.checked_add((slots as usize).checked_mul(ENTRY)?)?;
        (sound && end <= data.len()).then_some(Segment { at: at + SEGMENT_HEADER, count, mask: slots - 1, previous })
    }
    fn check(previous: u64, count: u64, slots: u64) -> u64 {
        let words = [previous, count, slots].map(u64::to_le_bytes).concat();
        hash_bytes_seeded(&words, MAGIC)
    }
    fn entry(&self, data: &[u8], slot: u64) -> (u64, u64) {
        let at = self.at + slot as usize * ENTRY;
        (word(data, at).unwrap_or(0), word(data, at + 8).unwrap_or(0))
    }
    pub fn find(&self, data: &[u8], key: Hash128) -> Option<u64> {
        let mut slot = key.0 & self.mask;
        for _ in 0..=self.mask {
            let (tag, offset) = self.entry(data, slot);
            if offset == 0 {
                return None;
            }
            if tag == key.0 && record_key(data, offset) == Some(key) {
                return Some(offset);
            }
            slot = (slot + 1) & self.mask;
        }
        None
    }
    pub fn entries<'d>(&'d self, data: &'d [u8]) -> impl Iterator<Item = (u64, u64)> + 'd {
        (0..=self.mask).map(|s| self.entry(data, s)).filter(|e| e.1 != 0)
    }
    pub fn append(out: &mut Vec<u8>, previous: u64, newest_first: &[(u64, u64)]) {
        let slots = (newest_first.len() as u64 * 3 / 2 + 1).next_power_of_two();
        let begin = out.len();
        out.resize(begin + SEGMENT_HEADER + slots as usize * ENTRY, 0);
        let (header, table) = out[begin..].split_at_mut(SEGMENT_HEADER);
        let table = table.as_chunks_mut::<ENTRY>().0;
        let mut count = 0;
        for &(tag, offset) in newest_first {
            let (tag_bytes, mut slot) = (tag.to_le_bytes(), (tag & (slots - 1)) as usize);
            while table[slot][8..] != [0; 8] && table[slot][..8] != tag_bytes {
                slot = (slot + 1) & (slots as usize - 1);
            }
            if table[slot][8..] == [0; 8] {
                table[slot][..8].copy_from_slice(&tag_bytes);
                table[slot][8..].copy_from_slice(&offset.to_le_bytes());
                count += 1;
            }
        }
        for (at, v) in header.as_chunks_mut::<8>().0.iter_mut().zip([previous, count, slots, Self::check(previous, count, slots)]) {
            *at = v.to_le_bytes();
        }
    }
}
