use dream_base::compact::{Reader, Writer};

const LEAST: usize = 8;
const HASH_BITS: u32 = 13;
const NOWHERE: u32 = u32::MAX;

pub struct Finder {
    places: Vec<u32>,
}
impl Default for Finder {
    fn default() -> Finder {
        Finder { places: vec![NOWHERE; 1 << HASH_BITS] }
    }
}

fn slot(bytes: &[u8; LEAST]) -> usize {
    (u64::from_le_bytes(*bytes).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (64 - HASH_BITS)) as usize
}
fn eight(bytes: &[u8], at: usize) -> Option<&[u8; LEAST]> {
    bytes.get(at..)?.first_chunk()
}
fn same<'a>(a: impl Iterator<Item = &'a u8>, b: impl Iterator<Item = &'a u8>) -> usize {
    a.zip(b).take_while(|(a, b)| a == b).count()
}

impl Finder {
    pub fn put(&mut self, before: &[u8], now: &[u8], out: &mut Vec<u8>) {
        self.places.fill(NOWHERE);
        for at in (0..before.len().saturating_sub(LEAST - 1)).rev() {
            self.places[slot(eight(before, at).expect("there are eight"))] = at as u32;
        }
        let mut w = Writer { out: std::mem::take(out), ..Writer::default() };
        w.len(now.len());
        let (mut at, mut done, mut expected) = (0, 0, 0);
        while let Some(here) = eight(now, at) {
            let is_same = |from: &usize| eight(before, *from) == Some(here);
            let next = expected + (at - done);
            let Some(from) = Some(next).filter(is_same).or_else(|| Some(self.places[slot(here)] as usize).filter(is_same)) else {
                at += 1;
                continue;
            };
            let back = same(before[..from].iter().rev(), now[done..at].iter().rev());
            let len = back + LEAST + same(before[from + LEAST..].iter(), now[at + LEAST..].iter());
            let (from, start) = (from - back, at - back);
            w.len(start - done);
            w.out.extend_from_slice(&now[done..start]);
            w.len(len);
            w.signed(from as i32 - expected as i32);
            at = start + len;
            (done, expected) = (at, from + len);
        }
        if done < now.len() {
            w.len(now.len() - done);
            w.out.extend_from_slice(&now[done..]);
        }
        *out = w.done();
    }
}

pub fn again(before: &[u8], put: &[u8]) -> Vec<u8> {
    let mut r = Reader::new(put);
    let len = r.len();
    let mut now = Vec::with_capacity(len);
    let mut expected = 0;
    while now.len() < len {
        let plain = r.len();
        now.extend_from_slice(&put[r.at..r.at + plain]);
        r.at += plain;
        if now.len() < len {
            let same = r.len();
            let from = (expected + r.signed()) as usize;
            now.extend_from_slice(&before[from..from + same]);
            expected = (from + same) as i32;
        }
    }
    now
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_is_put_after_another_comes_back() {
        let mut x = 5u64;
        let mut random = move |n: usize| {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (x >> 33) as usize % n
        };
        let mut finder = Finder::default();
        let mut out = vec![];
        for round in 0..3000 {
            let letters = [2, 5, 256][round % 3];
            let before: Vec<u8> = (0..random([1, 9, 90, 3000][round / 3 % 4])).map(|_| random(letters) as u8).collect();
            let mut now = before.clone();
            for _ in 0..random(6) {
                let at = random(now.len() + 1);
                let until = at + random(now.len() - at + 1).min(random(40) + 1);
                let new: Vec<u8> = (0..random(20)).map(|_| random(letters) as u8).collect();
                now.splice(at..until, new);
            }
            let start = out.len();
            finder.put(&before, &now, &mut out);
            assert_eq!(again(&before, &out[start..]), now, "round {round}");
        }
    }

    #[test]
    fn what_stays_the_same_takes_little_room() {
        let before: Vec<u8> = (0..4000u32).map(|i| (i.wrapping_mul(0x9E37_79B1) >> 13) as u8).collect();
        let mut now = before.clone();
        now.splice(1000..1010, [1; 30]);
        let mut out = vec![];
        Finder::default().put(&before, &now, &mut out);
        assert!(out.len() < 60, "{}", out.len());
    }
}
