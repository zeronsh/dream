pub use crate::packed::BLOCK;
pub type Block = [u8; BLOCK];

const HASH_BITS: u32 = 13;
const NOWHERE: u16 = u16::MAX;
const TRIES: usize = 4;
const LEAST: usize = 4;
const LEAST_AGAIN: usize = 2;
const LONG: usize = 64;
const VERY_LONG: usize = 256;
const NOT_WORTH_IT: usize = BLOCK * 15 / 16;

const LAST: u8 = 0;
const NEAR: u8 = 1;
const FAR: u8 = 2;
const BEFORE_LAST: u8 = 3;
const MOST_PLAIN: usize = 3;
const MOST_COPIED: usize = 15;
const AT_FIRST: [usize; 2] = [8, 4];

pub struct Packer {
    first: Box<[u16; 1 << HASH_BITS]>,
    next: Box<[u16; BLOCK]>,
}

impl Default for Packer {
    fn default() -> Packer {
        Packer { first: Box::new([0; 1 << HASH_BITS]), next: Box::new([0; BLOCK]) }
    }
}

#[derive(Clone, Copy, Default)]
struct Copied {
    gain: isize,
    len: usize,
    back: usize,
}

#[inline(always)]
fn four(block: &Block, at: usize) -> u32 {
    u32::from_le_bytes(block[at..at + 4].try_into().expect("four bytes"))
}
#[inline(always)]
fn eight(block: &Block, at: usize) -> u64 {
    u64::from_le_bytes(block[at..at + 8].try_into().expect("eight bytes"))
}
#[inline(always)]
fn slot(four: u32) -> usize {
    (four.wrapping_mul(0x9E37_79B1) >> (32 - HASH_BITS)) as usize
}
fn same(block: &Block, before: usize, at: usize) -> usize {
    let mut len = 0;
    while at + len + 8 <= BLOCK {
        let differs = eight(block, before + len) ^ eight(block, at + len);
        if differs != 0 {
            return len + differs.trailing_zeros() as usize / 8;
        }
        len += 8;
    }
    while at + len < BLOCK && block[before + len] == block[at + len] {
        len += 1;
    }
    len
}

fn put_rest(out: &mut Vec<u8>, mut rest: usize) {
    while rest >= 255 {
        out.push(255);
        rest -= 255;
    }
    out.push(rest as u8);
}
fn put(out: &mut Vec<u8>, plain: &[u8], copied: Copied, lately: &mut [usize; 2]) {
    let Copied { len, back, .. } = copied;
    let (kind, more) = match back {
        _ if len == 0 => (LAST, 0),
        _ if back == lately[0] => (LAST, len - LEAST_AGAIN),
        _ if back == lately[1] => (BEFORE_LAST, len - LEAST_AGAIN),
        _ => (if back < 256 { NEAR } else { FAR }, len - LEAST),
    };
    out.push(kind | (plain.len().min(MOST_PLAIN) as u8) << 2 | (more.min(MOST_COPIED) as u8) << 4);
    if plain.len() >= MOST_PLAIN {
        put_rest(out, plain.len() - MOST_PLAIN);
    }
    if more >= MOST_COPIED {
        put_rest(out, more - MOST_COPIED);
    }
    out.extend_from_slice(plain);
    match kind {
        NEAR => out.push(back as u8),
        FAR => out.extend_from_slice(&(back as u16).to_le_bytes()),
        _ => {}
    }
    if kind != LAST {
        *lately = [back, lately[0]];
    }
}

impl Packer {
    fn enter(&mut self, block: &Block, at: usize) {
        let first = &mut self.first[slot(four(block, at))];
        self.next[at] = std::mem::replace(first, at as u16);
    }
    fn best(&self, block: &Block, at: usize, lately: &[usize; 2]) -> Copied {
        let mut best = Copied::default();
        for back in lately.iter().copied().filter(|b| *b <= at) {
            let len = same(block, at - back, at);
            let gain = len as isize - 1;
            if len >= LEAST_AGAIN && gain > best.gain {
                best = Copied { gain, len, back };
            }
        }
        if best.len >= LONG {
            return best;
        }
        let here = four(block, at);
        let mut before = self.first[slot(here)];
        for _ in 0..TRIES {
            if before == NOWHERE {
                break;
            }
            let from = before as usize;
            if four(block, from) == here {
                let (len, back) = (same(block, from, at), at - from);
                let gain = len as isize - if back < 256 { 2 } else { 3 };
                if gain > best.gain {
                    best = Copied { gain, len, back };
                }
                if len >= LONG {
                    break;
                }
            }
            before = self.next[from];
        }
        best
    }
    pub fn pack(&mut self, block: &Block, out: &mut Vec<u8>) {
        let start = out.len();
        if block.as_chunks::<8>().0.iter().all(|w| *w == [0; 8]) {
            return;
        }
        self.first.fill(NOWHERE);
        let mut lately = AT_FIRST;
        let (mut at, mut done, mut entered) = (0, 0, 0);
        while at + 8 < BLOCK {
            while entered < at {
                self.enter(block, entered);
                entered += 1;
            }
            let mut best = self.best(block, at, &lately);
            if best.len == 0 {
                at += 1 + ((at - done) >> 6);
                continue;
            }
            while best.len < LONG / 2 && at + 9 < BLOCK {
                self.enter(block, at);
                entered = at + 1;
                let later = self.best(block, at + 1, &lately);
                if later.gain <= best.gain + 1 {
                    break;
                }
                best = later;
                at += 1;
            }
            while at > done && at > best.back && block[at - 1] == block[at - 1 - best.back] {
                at -= 1;
                best.len += 1;
            }
            put(out, &block[done..at], best, &mut lately);
            at += best.len;
            done = at;
            if best.len > VERY_LONG {
                entered = entered.max(at - 8);
            }
        }
        put(out, &block[done..], Copied::default(), &mut lately);
        if out.len() - start > NOT_WORTH_IT {
            out.truncate(start);
            out.extend_from_slice(block);
        }
    }
}

const WIDE: usize = 16;
const HALF: usize = WIDE / 2;

const ONE_OF_EACH: [(u64, u64, usize); HALF] = {
    let mut all = [(0, 0, HALF); HALF];
    let mut back = 1;
    while back < HALF {
        let (mut times, mut at) = (0, 0);
        while at < HALF {
            times |= 1 << (8 * at);
            at += back;
        }
        all[back] = ((1 << (8 * back)) - 1, times, HALF / back * back);
        back += 1;
    }
    all
};

#[cold]
fn rest(packed: &[u8], from: &mut usize) -> usize {
    let mut rest = 0;
    while let Some(byte) = packed.get(*from) {
        *from += 1;
        rest += *byte as usize;
        if *byte != 255 {
            break;
        }
    }
    rest
}

#[inline(always)]
unsafe fn copy<const STEP: usize>(source: *const u8, target: *mut u8) {
    unsafe { target.cast::<[u8; STEP]>().write_unaligned(source.cast::<[u8; STEP]>().read_unaligned()) }
}
#[inline(always)]
unsafe fn repeat(target: *mut u8, back: usize, len: usize) {
    unsafe {
        let source = target.sub(back);
        if back >= WIDE {
            copy::<WIDE>(source, target);
            (WIDE..len).step_by(WIDE).for_each(|at| copy::<WIDE>(source.add(at), target.add(at)));
        } else if back >= HALF {
            copy::<HALF>(source, target);
            (HALF..len).step_by(HALF).for_each(|at| copy::<HALF>(source.add(at), target.add(at)));
        } else {
            let (once, times, step) = ONE_OF_EACH[back & (HALF - 1)];
            let all = (u64::from_le(source.cast::<u64>().read_unaligned()) & once).wrapping_mul(times).to_le();
            (0..len.min(LONG)).step_by(step).for_each(|at| target.add(at).cast::<u64>().write_unaligned(all));
        }
    }
}
unsafe fn repeat_for_long(out: &mut Block, to: usize, back: usize, len: usize) {
    let (mut done, room) = (0, BLOCK - to);
    if len.min(room) > 2 * WIDE && room > 2 * WIDE {
        let every = back * WIDE.div_ceil(back);
        while back < WIDE && done < every {
            out[to + done] = out[to + done - back];
            done += 1;
        }
        while done < len && done + WIDE <= room {
            unsafe { copy::<WIDE>(out.as_ptr().add(to + done - every), out.as_mut_ptr().add(to + done)) };
            done += WIDE;
        }
    }
    (done..len).for_each(|i| out[to + i] = out[to + i - back]);
}

const OF_NEXT: [usize; 4] = [0, 0xff, 0xffff, 0];
const OF_LATELY: [usize; 4] = [usize::MAX, 0, 0, usize::MAX];
const SHORTEST: [usize; 4] = [LEAST_AGAIN, LEAST, LEAST, LEAST_AGAIN];
const BYTES: [usize; 4] = [0, 1, 2, 0];

pub fn unpack(packed: &[u8], out: &mut Block) -> bool {
    if packed.is_empty() {
        out.fill(0);
        return true;
    }
    if packed.len() == BLOCK {
        out.copy_from_slice(packed);
        return true;
    }
    let mut lately = AT_FIRST;
    let (mut from, mut to) = (0, 0);
    while let Some(&token) = packed.get(from) {
        from += 1;
        let (kind, mut plain, mut len) = ((token & 3) as usize, (token >> 2) as usize & MOST_PLAIN, (token >> 4) as usize);
        if plain == MOST_PLAIN {
            plain += rest(packed, &mut from);
        }
        if len == MOST_COPIED {
            len += rest(packed, &mut from);
        }
        let is_roomy = plain <= WIDE && from + WIDE + 2 <= packed.len() && to + 2 * WIDE <= BLOCK;
        let next = if is_roomy {
            unsafe {
                copy::<WIDE>(packed.as_ptr().add(from), out.as_mut_ptr().add(to));
                u16::from_le(packed.as_ptr().add(from + plain).cast::<u16>().read_unaligned()) as usize
            }
        } else {
            let (Some(source), Some(target)) = (packed.get(from..from + plain), out.get_mut(to..to + plain)) else { return false };
            target.copy_from_slice(source);
            if to + plain == BLOCK {
                return from + plain == packed.len();
            }
            let byte = |at: usize| packed.get(from + plain + at).copied().unwrap_or(0) as usize;
            byte(0) | byte(1) << 8
        };
        (from, to) = (from + plain + BYTES[kind], to + plain);
        let back = next & OF_NEXT[kind] | lately[kind >> 1] & OF_LATELY[kind];
        if kind != LAST as usize {
            lately = [back, lately[0]];
        }
        len += SHORTEST[kind];
        if back.wrapping_sub(1) >= to || len > BLOCK - to {
            return false;
        }
        if len <= LONG && to + LONG + WIDE <= BLOCK {
            unsafe { repeat(out.as_mut_ptr().add(to), back, len) };
        } else {
            unsafe { repeat_for_long(out, to, back, len) };
        }
        to += len;
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    fn random(x: &mut u64) -> usize {
        *x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (*x >> 33) as usize
    }
    fn some_block(x: &mut u64, round: usize) -> Box<Block> {
        let mut block = Box::new([0; BLOCK]);
        let mut at = 0;
        while at < BLOCK && round > 0 {
            let len = (1 + random(x) % [1, 5, 40, 700, 8 * BLOCK][round % 5]).min(BLOCK - at);
            match random(x) % 5 {
                0 => {}
                1 if at > 0 => {
                    let back = 1 + random(x) % at.min([3, 9, 20, 300, BLOCK][round / 5 % 5]);
                    (at..at + len).for_each(|i| block[i] = block[i - back]);
                }
                2 => {
                    let every = [4, 8, 24][random(x) % 3];
                    (at..at + len).for_each(|i| block[i] = if i % every == 0 { random(x) as u8 } else { (i % every == 1) as u8 });
                }
                3 => block[at..at + len].fill(random(x) as u8),
                _ => block[at..at + len].iter_mut().for_each(|b| *b = random(x) as u8),
            }
            at += len;
        }
        block
    }

    #[test]
    fn a_block_comes_back_as_it_was() {
        let mut x = 7;
        let mut packer = Packer::default();
        for round in 0..1500 {
            let block = some_block(&mut x, round);
            let mut packed = vec![5];
            packer.pack(&block, &mut packed);
            assert!(packed.len() <= BLOCK + 1 && (round > 0 || packed.len() == 1));
            let mut again = Box::new([9; BLOCK]);
            assert!(unpack(&packed[1..], &mut again) && again == block, "round {round}");
            assert!(packed.len() == BLOCK + 1 || packed.len() == 1 || byte_by_byte(&packed[1..], &mut again) && again == block, "round {round}");
        }
    }

    #[test]
    fn numbers_and_records_take_little_room() {
        let mut packer = Packer::default();
        let mut block = Box::new([0; BLOCK]);
        for (i, record) in block.chunks_exact_mut(16).enumerate() {
            record[..4].copy_from_slice(&(i as u32).to_le_bytes());
            record[8..12].copy_from_slice(&(i as u32 % 7).to_le_bytes());
        }
        let mut packed = vec![];
        packer.pack(&block, &mut packed);
        assert!(packed.len() * 3 < BLOCK, "{}", packed.len());
    }

    #[test]
    fn damage_never_reaches_beyond_the_block() {
        let mut x = 3;
        let mut packer = Packer::default();
        for round in 1..60 {
            let mut block = some_block(&mut x, round);
            let mut packed = vec![];
            packer.pack(&block, &mut packed);
            for _ in 0..if packed.is_empty() { 0 } else { 400 } {
                let mut damaged = packed.clone();
                damaged.truncate(1 + random(&mut x) % packed.len());
                for _ in 0..random(&mut x) % 4 {
                    let at = random(&mut x) % damaged.len();
                    damaged[at] = random(&mut x) as u8;
                }
                unpack(&damaged, &mut block);
            }
        }
    }

    fn byte_by_byte(packed: &[u8], out: &mut Block) -> bool {
        let (mut from, mut to, mut lately) = (0, 0, AT_FIRST);
        let next = |from: &mut usize| {
            *from += 1;
            packed.get(*from - 1).map(|b| *b as usize)
        };
        let more = |from: &mut usize, most: usize, len: usize| {
            let mut all = len;
            while len == most {
                let byte = next(from).unwrap_or(0);
                all += byte;
                if byte != 255 {
                    break;
                }
            }
            all
        };
        while let Some(token) = next(&mut from) {
            let plain = more(&mut from, 3, token >> 2 & 3);
            let len = more(&mut from, 15, token >> 4);
            for _ in 0..plain {
                let (Some(byte), Some(target)) = (next(&mut from), out.get_mut(to)) else { return false };
                (*target, to) = (byte as u8, to + 1);
            }
            if to == BLOCK {
                return from == packed.len();
            }
            let (back, least) = match token & 3 {
                0 => (lately[0], 2),
                3 => (lately[1], 2),
                1 => (next(&mut from).unwrap_or(0), 4),
                _ => (next(&mut from).unwrap_or(0) | next(&mut from).unwrap_or(0) << 8, 4),
            };
            if token & 3 != 0 {
                lately = [back, lately[0]];
            }
            if back == 0 || back > to || to + len + least > BLOCK {
                return false;
            }
            for _ in 0..len + least {
                (out[to], to) = (out[to - back], to + 1);
            }
        }
        false
    }

    #[test]
    fn a_block_is_unpacked_as_byte_by_byte() {
        let mut x = 11;
        let (mut wide, mut slow) = (Box::new([0; BLOCK]), Box::new([0; BLOCK]));
        let mut whole = 0;
        for round in 0..6000 {
            let (mut packed, mut to) = (Vec::new(), 0);
            while to < BLOCK {
                let most = [1, 9, 40, 700][random(&mut x) % 4];
                let plain = (random(&mut x) % (most + 1)).min(BLOCK - to);
                let reach = (to + plain).min([3, 8, 20, u16::MAX as usize][random(&mut x) % 4]);
                let room = BLOCK - to - plain;
                let len = if reach == 0 || room < LEAST { 0 } else { LEAST + random(&mut x) % (room - LEAST + 1).min(most) };
                let kind = if len == 0 { 0 } else { random(&mut x) % 4 };
                let least = if matches!(kind, 1 | 2) { LEAST } else { LEAST_AGAIN };
                let (few, many) = (plain.min(MOST_PLAIN), len.saturating_sub(least).min(MOST_COPIED));
                packed.push((kind | few << 2 | many << 4) as u8);
                if few == MOST_PLAIN {
                    put_rest(&mut packed, plain - few);
                }
                if many == MOST_COPIED {
                    put_rest(&mut packed, len - least - many);
                }
                packed.extend((0..plain).map(|_| random(&mut x) as u8));
                let back = 1 + random(&mut x) % reach.max(1);
                match kind {
                    1 => packed.push(back as u8),
                    2 => packed.extend_from_slice(&(back as u16).to_le_bytes()),
                    _ => {}
                }
                to += plain + len;
                if to == BLOCK && len > 0 {
                    packed.push(0);
                }
            }
            if packed.len() == BLOCK {
                continue;
            }
            if round % 3 == 0 {
                let at = random(&mut x) % packed.len();
                packed[at] ^= 1 << (random(&mut x) % 8);
            }
            let same = unpack(&packed, &mut wide);
            assert_eq!(same, byte_by_byte(&packed, &mut slow), "round {round}");
            if same {
                whole += 1;
                assert!(wide == slow, "round {round}");
            }
        }
        assert!(whole > 1000, "{whole}");
    }
}
