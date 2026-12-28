pub const BLOCK: usize = if cfg!(target_arch = "aarch64") { 16 << 10 } else { 8 << 10 };
pub const WORDS: usize = BLOCK / 4;
pub type Block = [u32; WORDS];

const HASH_BITS: u32 = 11;
const MOST: usize = 255;
const LEAST: usize = 4;
const NOT_WORTH_IT: usize = WORDS * 15 / 16;

pub struct Packer {
    seen: Box<[u16; 1 << HASH_BITS]>,
}

impl Default for Packer {
    fn default() -> Packer {
        Packer { seen: Box::new([0; 1 << HASH_BITS]) }
    }
}

fn put(out: &mut Vec<u32>, mut plain: &[u32], mut len: usize, back: usize) {
    while plain.len() > MOST {
        let (now, rest) = plain.split_at(MOST);
        out.push(MOST as u32);
        out.extend_from_slice(now);
        plain = rest;
    }
    while !plain.is_empty() || len > 0 {
        let now = len.min(MOST);
        out.push(plain.len() as u32 | (now as u32) << 8 | (back as u32) << 16);
        out.extend_from_slice(std::mem::take(&mut plain));
        len -= now;
    }
}

impl Packer {
    pub fn pack(&mut self, block: &Block, out: &mut Vec<u32>) {
        let start = out.len();
        if block.iter().all(|w| *w == 0) {
            return;
        }
        self.seen.fill(0);
        let (mut at, mut done) = (1, 0);
        while at + 1 < WORDS {
            let pair = block[at] as u64 | (block[at + 1] as u64) << 32;
            let slot = &mut self.seen[(pair.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (64 - HASH_BITS)) as usize];
            let before = std::mem::replace(slot, at as u16) as usize;
            if block[before] != block[at] || block[before + 1] != block[at + 1] {
                at += 1 + ((at - done) >> 6);
                continue;
            }
            let len = 2 + block[at + 2..].iter().zip(&block[before + 2..]).take_while(|(a, b)| a == b).count();
            if len < LEAST {
                at += 1;
                continue;
            }
            put(out, &block[done..at], len, at - before);
            at += len;
            done = at;
        }
        put(out, &block[done..], 0, 0);
        if out.len() - start > NOT_WORTH_IT {
            out.truncate(start);
            out.extend_from_slice(block);
        }
    }
}

macro_rules! in_wide_steps {
    ($run:ident($($name:ident: $ty:ty),*) $(-> $out:ty)?) => {{
        #[cfg(target_arch = "x86_64")]
        {
            #[target_feature(enable = "avx2")]
            fn wide($($name: $ty),*) $(-> $out)? {
                $run($($name),*)
            }
            if std::arch::is_x86_feature_detected!("avx2") {
                return unsafe { wide($($name),*) };
            }
        }
        $run($($name),*)
    }};
}
pub(crate) use in_wide_steps;

const LONG: usize = 16;
const WIDE: usize = 8;

#[inline(always)]
unsafe fn copy_wide(source: *const u32, target: *mut u32, len: usize) {
    unsafe {
        target.copy_from_nonoverlapping(source, WIDE);
        let mut done = WIDE;
        while done < len {
            target.add(done).copy_from_nonoverlapping(source.add(done), WIDE);
            done += WIDE;
        }
    }
}
#[inline(always)]
unsafe fn copy_apart(source: *const u32, target: *mut u32, len: usize) {
    unsafe { if len > LONG { target.copy_from_nonoverlapping(source, len) } else { copy_wide(source, target, len) } }
}
#[inline(always)]
unsafe fn repeat(target: *mut u32, back: usize, len: usize) {
    unsafe {
        let source = target.sub(back);
        match back {
            1 | 2 => {
                let two = *source as u64 | (*source.add(back - 1) as u64) << 32;
                for done in (0..len).step_by(WIDE) {
                    target.add(done).cast::<[u64; WIDE / 2]>().write_unaligned([two; WIDE / 2]);
                }
            }
            3 => (0..len).for_each(|i| *target.add(i) = *source.add(i)),
            4..WIDE => {
                target.copy_from_nonoverlapping(source, WIDE / 2);
                target.add(WIDE / 2).copy_from_nonoverlapping(source.add(WIDE / 2), WIDE / 2);
                if len > WIDE {
                    copy_wide(target.add(WIDE).sub(2 * back), target.add(WIDE), len - WIDE);
                }
            }
            _ => copy_wide(source, target, len),
        }
    }
}

pub fn unpack(packed: &[u32], out: &mut Block) -> bool {
    in_wide_steps!(with_steps(packed: &[u32], out: &mut Block) -> bool)
}

#[inline(always)]
fn with_steps(packed: &[u32], out: &mut Block) -> bool {
    if packed.is_empty() {
        out.fill(0);
        return true;
    }
    if packed.len() == WORDS {
        out.copy_from_slice(packed);
        return true;
    }
    let (mut from, mut to) = (0, 0);
    while let Some(&word) = packed.get(from) {
        let (plain, len, back) = ((word & 255) as usize, (word >> 8 & 255) as usize, (word >> 16) as usize);
        let [read, copied] = [from + 1 + plain, to + plain];
        let is_roomy = read + WIDE <= packed.len() && copied + len + WIDE <= WORDS;
        if !is_roomy && (read > packed.len() || copied + len > WORDS) || len > 0 && back.wrapping_sub(1) >= copied {
            return false;
        }
        unsafe {
            let (plain_at, start) = (packed.as_ptr().add(from + 1), out.as_mut_ptr());
            let target = start.add(copied);
            if is_roomy {
                copy_apart(plain_at, start.add(to), plain);
                if len > 0 {
                    if back >= len.max(WIDE) { copy_apart(target.sub(back), target, len) } else { repeat(target, back, len) }
                }
            } else {
                start.add(to).copy_from_nonoverlapping(plain_at, plain);
                (0..len).for_each(|i| *target.add(i) = *target.add(i).sub(back));
            }
        }
        (from, to) = (read, copied + len);
    }
    to == WORDS
}

#[cfg(test)]
mod tests {
    use super::*;

    fn random(x: &mut u64) -> u32 {
        *x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (*x >> 33) as u32
    }

    #[test]
    fn a_block_comes_back_as_it_was() {
        let mut x = 7;
        let mut packer = Packer::default();
        for round in 0..400 {
            let mut block = Box::new([0; WORDS]);
            let mut at = 0;
            while at < WORDS && round > 0 {
                let len = (1 + random(&mut x) as usize % [1, 5, 40, 700, WORDS][round % 5]).min(WORDS - at);
                match random(&mut x) % 4 {
                    0 => {}
                    1 if at > 0 => {
                        let back = 1 + random(&mut x) as usize % at.min([3, 100, WORDS][round % 3]);
                        (at..at + len).for_each(|i| block[i] = block[i - back]);
                    }
                    2 => block[at..at + len].fill(random(&mut x)),
                    _ => block[at..at + len].iter_mut().for_each(|w| *w = random(&mut x)),
                }
                at += len;
            }
            let mut packed = vec![5];
            packer.pack(&block, &mut packed);
            assert!(packed.len() <= WORDS + 1 && (round > 0 || packed.len() == 1));
            let mut again = Box::new([9; WORDS]);
            assert!(unpack(&packed[1..], &mut again) && again == block, "round {round}");
        }
    }

    #[test]
    fn damage_never_reaches_beyond_the_block() {
        let mut x = 3;
        let mut packer = Packer::default();
        let mut block = Box::new([0; WORDS]);
        block.iter_mut().enumerate().for_each(|(i, w)| *w = (i as u32 / 7).wrapping_mul(0x9E37_79B9) >> 28);
        let mut packed = vec![];
        packer.pack(&block, &mut packed);
        for _ in 0..20_000 {
            let mut damaged = packed.clone();
            damaged.truncate(1 + random(&mut x) as usize % packed.len());
            for _ in 0..random(&mut x) % 4 {
                let at = random(&mut x) as usize % damaged.len();
                damaged[at] = random(&mut x);
            }
            unpack(&damaged, &mut block);
        }
    }

    fn word_by_word(packed: &[u32], out: &mut Block) -> bool {
        let (mut from, mut to) = (0, 0);
        while from < packed.len() {
            let [plain, len, back] = [packed[from] & 255, packed[from] >> 8 & 255, packed[from] >> 16].map(|x| x as usize);
            from += 1;
            if from + plain > packed.len() || to + plain + len > WORDS || len > 0 && (back == 0 || back > to + plain) {
                return false;
            }
            for _ in 0..plain {
                (out[to], from, to) = (packed[from], from + 1, to + 1);
            }
            for _ in 0..len {
                (out[to], to) = (out[to - back], to + 1);
            }
        }
        to == WORDS
    }

    #[test]
    fn steps_of_every_width_give_the_same_block() {
        let mut x = 5;
        let mut packer = Packer::default();
        for round in 0..200 {
            let mut block = Box::new([0; WORDS]);
            (0..WORDS).for_each(|i| block[i] = if random(&mut x) % 3 == 0 { random(&mut x) % 7 } else { block[i.saturating_sub(1 + round % 40)] });
            let mut packed = vec![];
            packer.pack(&block, &mut packed);
            let (mut one, mut other) = (Box::new([1; WORDS]), Box::new([2; WORDS]));
            assert!(unpack(&packed, &mut one) && with_steps(&packed, &mut other) && one == block && other == block, "round {round}");
        }
    }

    #[test]
    fn a_block_is_unpacked_as_word_by_word() {
        let mut x = 11;
        let (mut wide, mut slow) = (Box::new([0; WORDS]), Box::new([0; WORDS]));
        let mut whole = 0;
        for round in 0..3000 {
            let (mut packed, mut to) = (Vec::new(), 0);
            while to < WORDS {
                let most = [1, 9, 40, MOST][random(&mut x) as usize % 4];
                let plain = (random(&mut x) as usize % (most + 1)).min(WORDS - to);
                let reach = (to + plain).min([3, 8, 20, 65535][random(&mut x) as usize % 4]);
                let len = if reach == 0 { 0 } else { (random(&mut x) as usize % (most + 1)).min(WORDS - to - plain) };
                let back = if len == 0 { 0 } else { 1 + random(&mut x) as usize % reach };
                packed.push((plain | len << 8 | back << 16) as u32);
                packed.extend((0..plain).map(|_| random(&mut x)));
                to += plain + len;
            }
            if packed.len() == WORDS {
                continue;
            }
            if round % 3 == 0 {
                let at = random(&mut x) as usize % packed.len();
                packed[at] ^= 1 << (random(&mut x) % 32);
            }
            let same = unpack(&packed, &mut wide);
            assert_eq!(same, word_by_word(&packed, &mut slow), "round {round}");
            if same {
                whole += 1;
                assert!(wide == slow, "round {round}");
            }
        }
        assert!(whole > 2000, "{whole}");
    }
}
