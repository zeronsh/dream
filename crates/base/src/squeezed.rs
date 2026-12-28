const LEAST: usize = 4;
const TRIES: usize = 12;
const LONG: usize = 64;
const BITS: u32 = 16;

fn number(out: &mut Vec<u8>, mut n: usize) {
    while n >= 128 {
        out.push(n as u8 | 128);
        n >>= 7;
    }
    out.push(n as u8);
}
fn size(n: usize) -> usize {
    (usize::BITS - (n | 1).leading_zeros()).div_ceil(7) as usize
}

struct Places<'a> {
    all: &'a [u8],
    last: Vec<usize>,
    before: Vec<usize>,
}
impl Places<'_> {
    fn enter(&mut self, at: usize) -> Option<usize> {
        let here = u32::from_le_bytes(*self.all.get(at..)?.first_chunk()?);
        let last = &mut self.last[(here.wrapping_mul(0x9E37_79B1) >> (32 - BITS)) as usize];
        self.before[at] = std::mem::replace(last, at + 1);
        self.before[at].checked_sub(1)
    }
    fn look(&mut self, at: usize) -> (usize, usize, usize) {
        let mut best = (0, 0, 0);
        let mut place = self.enter(at);
        for _ in 0..TRIES {
            let Some(from) = place else { break };
            if self.all.get(from + best.1) == self.all.get(at + best.1) {
                let mut len = 0;
                while at + len < self.all.len() && self.all[from + len] == self.all[at + len] {
                    len += 1;
                }
                let gain = len.saturating_sub(1 + size(at - from));
                if len >= LEAST && gain > best.0 {
                    best = (gain, len, at - from);
                }
            }
            if best.1 >= LONG {
                break;
            }
            place = self.before[from].checked_sub(1);
        }
        best
    }
}

pub fn squeeze(all: &[u8]) -> Vec<u8> {
    let mut places = Places { all, last: vec![0; 1 << BITS], before: vec![0; all.len()] };
    let (mut out, mut done, mut at) = (vec![], 0, 0);
    while at < all.len() {
        let mut found = places.look(at);
        let mut entered = at + 1;
        while found.0 > 0 && found.1 < LONG {
            let later = places.look(at + 1);
            entered = at + 2;
            if later.0 <= found.0 {
                break;
            }
            (found, at) = (later, at + 1);
        }
        let (gain, len, back) = found;
        if gain == 0 {
            at += 1;
            continue;
        }
        number(&mut out, at - done);
        out.extend_from_slice(&all[done..at]);
        number(&mut out, len);
        number(&mut out, back);
        at += len;
        (entered..at).for_each(|i| _ = places.enter(i));
        done = at;
    }
    number(&mut out, all.len() - done);
    out.extend_from_slice(&all[done..]);
    out
}

pub fn loosen(squeezed: &[u8], len: usize) -> Vec<u8> {
    fn number(rest: &mut &[u8]) -> usize {
        let (mut sum, mut shift) = (0, 0);
        loop {
            let (byte, after) = rest.split_first().expect("a number ends");
            *rest = after;
            sum |= (*byte as usize & 127) << shift;
            shift += 7;
            if *byte < 128 {
                return sum;
            }
        }
    }
    let mut out = Vec::with_capacity(len);
    let mut rest = squeezed;
    loop {
        let plain = number(&mut rest);
        let (plain, after) = rest.split_at(plain);
        out.extend_from_slice(plain);
        rest = after;
        if rest.is_empty() {
            return out;
        }
        let (len, back) = (number(&mut rest), number(&mut rest));
        for at in out.len() - back..out.len() - back + len {
            out.push(out[at]);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_is_squeezed_comes_back() {
        let mut x = 7u64;
        let mut random = move |n: usize| {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (x >> 33) as usize % n
        };
        for round in 0..2000 {
            let letters = [1, 2, 5, 256][round % 4];
            let mut all: Vec<u8> = vec![];
            for _ in 0..random(12) {
                if all.is_empty() || random(2) == 0 {
                    (0..random(200)).for_each(|_| all.push(random(letters) as u8));
                } else {
                    let (from, len) = (random(all.len()), random(300));
                    (from..from + len).for_each(|i| all.push(all[i]));
                }
            }
            assert_eq!(loosen(&squeeze(&all), all.len()), all, "round {round}");
        }
        let text = include_bytes!("kept.rs");
        assert!(squeeze(text).len() * 2 < text.len(), "{}", squeeze(text).len());
    }
}
