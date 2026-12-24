use crate::recall::{Reader, word};

#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Course {
    pub loops: Vec<Option<Vec<bool>>>,
    pub slow: Vec<u32>,
    pub open: Vec<u32>,
}

impl Course {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = vec![];
        let known = self.loops.iter().rposition(Option::is_some).map_or(0, |i| i + 1);
        word(&mut out, known);
        for l in &self.loops[..known] {
            word(&mut out, l.as_ref().map_or(0, |l| l.len() + 1));
            out.extend(l.iter().flat_map(|l| l.chunks(8)).map(|c| c.iter().rev().fold(0, |all, kept| all << 1 | *kept as u8)));
        }
        let mut next = 0;
        for i in &self.slow {
            word(&mut out, ((i - next) as usize) << 1 | self.open.binary_search(i).is_ok() as usize);
            next = i + 1;
        }
        out
    }
    pub fn decode(data: &[u8]) -> Option<Course> {
        let mut r = Reader(data);
        let mut out = Course::default();
        for _ in 0..r.word()? {
            let mut kept = None;
            if let Some(n) = r.word()?.checked_sub(1) {
                let mut all = Vec::with_capacity(n.min(1 << 12));
                for _ in 0..n.div_ceil(8) {
                    let eight = r.byte()?;
                    all.extend((0..8).map(|i| eight >> i & 1 == 1));
                }
                all.truncate(n);
                kept = Some(all);
            }
            out.loops.push(kept);
        }
        let mut next = 0u32;
        while !r.0.is_empty() {
            let v = r.word()?;
            let i = next.checked_add((v >> 1) as u32)?;
            out.slow.push(i);
            if v & 1 == 1 {
                out.open.push(i);
            }
            next = i + 1;
        }
        Some(out)
    }
}
