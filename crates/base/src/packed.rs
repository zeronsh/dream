pub const BLOCK: usize = 32 << 10;
pub const WORDS: usize = BLOCK / 4;
pub type Block = [u32; WORDS];

const HASH_BITS: u32 = 13;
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

const WIDE_PLAIN: usize = 8;
const WIDE_COPY: usize = 4;

pub fn unpack(packed: &[u32], out: &mut Block) -> bool {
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
        from += 1;
        let (plain, len, back) = ((word & 255) as usize, (word >> 8 & 255) as usize, (word >> 16) as usize);
        let has_copy = len > 0;
        if from + plain > packed.len() || to + plain + len > WORDS || has_copy && (back == 0 || back > to + plain) {
            return false;
        }
        unsafe {
            let is_wide = plain <= WIDE_PLAIN && from + WIDE_PLAIN <= packed.len() && to + WIDE_PLAIN <= WORDS;
            let (source, target) = (packed.as_ptr().add(from), out.as_mut_ptr().add(to));
            if is_wide {
                target.copy_from_nonoverlapping(source, WIDE_PLAIN);
            } else {
                target.copy_from_nonoverlapping(source, plain);
            }
            from += plain;
            to += plain;
            if !has_copy {
                continue;
            }
            let target = out.as_mut_ptr().add(to);
            let source = target.sub(back);
            if back >= WIDE_COPY && to + len + WIDE_COPY <= WORDS {
                (0..len).step_by(WIDE_COPY).for_each(|i| target.add(i).copy_from_nonoverlapping(source.add(i), WIDE_COPY));
            } else if back < 3 && to + len + WIDE_COPY <= WORDS {
                let again = [*source, *source.add(back - 1), *source, *source.add(back - 1)];
                (0..len).step_by(WIDE_COPY).for_each(|i| target.add(i).copy_from_nonoverlapping(again.as_ptr(), WIDE_COPY));
            } else {
                (0..len).for_each(|i| *target.add(i) = *source.add(i));
            }
            to += len;
        }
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
}
