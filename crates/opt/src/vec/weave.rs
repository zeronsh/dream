use super::widen::Parts;
use crate::loops::edit::Emit;
use dream_base::FxHashSet;
use dream_ir::*;

const MOST_BITS: usize = 10;
const MOST_STEPS: usize = 6;
type Bits = [u8; MOST_BITS];

#[derive(Clone, Copy)]
struct Step {
    from: Bits,
    with: Option<usize>,
}

struct Shape {
    lane: usize,
    within: usize,
    registers: usize,
    bytes: u32,
}

impl Shape {
    fn steps(&self) -> Vec<Step> {
        let mut same = [0; MOST_BITS];
        same.iter_mut().enumerate().for_each(|(i, b)| *b = i as u8);
        let mut out = vec![];
        for j in 0..self.registers {
            let r = self.lane + j;
            for k in 0..self.within {
                let mut from = same;
                from[k] = r as u8;
                (k + 1..self.within).for_each(|i| from[i] = i as u8 - 1);
                from[r] = self.within as u8 - 1;
                out.push(Step { from, with: Some(j) });
            }
            if self.bytes == 4 {
                let mut from = same;
                from[r] = 0;
                (0..self.within - 1).for_each(|i| from[i] = i as u8 + 1);
                from[self.within - 1] = r as u8;
                out.push(Step { from, with: Some(j) });
            }
            if self.lane > self.within {
                let mut from = same;
                from.swap(self.lane - 1, r);
                out.push(Step { from, with: Some(j) });
            }
        }
        for code in 0..self.within.pow(self.within as u32) {
            let order: Vec<u8> = (0..self.within).map(|i| (code / self.within.pow(i as u32) % self.within) as u8).collect();
            let distinct = (0..self.within as u8).all(|b| order.contains(&b));
            if distinct && order.iter().enumerate().any(|(i, b)| i != *b as usize) {
                let mut from = same;
                from[..self.within].copy_from_slice(&order);
                out.push(Step { from, with: None });
            }
        }
        out
    }

    fn route(&self, want: &[u8]) -> Option<(Vec<Step>, Bits)> {
        let steps = self.steps();
        let mut start = [0; MOST_BITS];
        start.iter_mut().enumerate().for_each(|(i, b)| *b = i as u8);
        let mut seen: FxHashSet<Bits> = FxHashSet::default();
        seen.insert(start);
        let mut reached: Vec<(Bits, usize, usize)> = vec![(start, 0, 0)];
        let (mut first, mut last) = (0, 1);
        for _ in 0..=MOST_STEPS {
            for at in first..last {
                if reached[at].0[..self.lane] == want[..self.lane] {
                    let (end, mut at) = (reached[at].0, at);
                    let mut path = vec![];
                    while at != 0 {
                        path.push(steps[reached[at].2]);
                        at = reached[at].1;
                    }
                    path.reverse();
                    return Some((path, end));
                }
            }
            for at in first..last {
                for (k, s) in steps.iter().enumerate() {
                    let now = reached[at].0;
                    let next = s.from.map(|b| now[b as usize]);
                    if seen.insert(next) {
                        reached.push((next, at, k));
                    }
                }
            }
            (first, last) = (last, reached.len());
        }
        None
    }
}

fn shape(count: usize, lanes: u32, bytes: u32) -> Option<Shape> {
    let whole = lanes * bytes;
    let fits = count.is_power_of_two() && count > 1 && lanes >= 2 && matches!(whole, 16 | 32);
    let (lane, registers) = (lanes.trailing_zeros() as usize, count.trailing_zeros() as usize);
    (fits && lane + registers <= MOST_BITS).then_some(Shape { lane, within: (16 / bytes).trailing_zeros() as usize, registers, bytes })
}

fn weave(e: &mut Emit, parts: &[Value], want: &[u8]) -> Option<Parts> {
    let ty = e.f.ty(parts[0]);
    let lanes = ty.lanes();
    let s = shape(parts.len(), lanes, ty.scalar_bytes())?;
    let (path, end) = s.route(want)?;
    let mut now = parts.to_vec();
    for step in path {
        let source = |q: usize| (0..s.lane + s.registers).fold(0, |p, i| p | (q >> i & 1) << step.from[i]);
        let mask = |high: usize, j: usize| -> Vec<u8> {
            (0..lanes as usize)
                .map(|t| {
                    let p = source(t | high << (s.lane + j));
                    (p & (lanes as usize - 1) | (p >> (s.lane + j) & 1) << s.lane) as u8
                })
                .collect()
        };
        match step.with {
            None => now.iter_mut().for_each(|x| *x = e.shuffle(*x, *x, mask(0, 0))),
            Some(j) => {
                let (low, high) = (mask(0, j), mask(1, j));
                for a in (0..now.len()).filter(|a| a >> j & 1 == 0) {
                    let b = a | 1 << j;
                    let (x, y) = (now[a], now[b]);
                    now[a] = e.shuffle(x, y, low.clone());
                    now[b] = e.shuffle(x, y, high.clone());
                }
            }
        }
    }
    let of = |i: usize| (0..s.registers).fold(0, |at, j| {
        let k = (0..s.registers).find(|k| want[s.lane + k] == end[s.lane + j]).unwrap();
        at | (i >> k & 1) << j
    });
    Some((0..now.len()).map(|i| now[of(i)]).collect())
}

pub fn stages(parts: u32, bytes: u32, whole: u32, apart: bool) -> Option<u32> {
    let across = (whole > 16) as u32;
    let within = if bytes == 8 { 1 } else { parts.trailing_zeros() + (apart && bytes < 4) as u32 };
    (parts.is_power_of_two() && parts > 1 && matches!(whole, 16 | 32)).then_some(within + across)
}

fn apart_bits(s: &Shape) -> Vec<u8> {
    let all = s.lane + s.registers;
    (0..all).map(|i| ((i + s.registers) % all) as u8).collect()
}
fn joined_bits(s: &Shape) -> Vec<u8> {
    let all = s.lane + s.registers;
    (0..all).map(|i| ((i + s.lane) % all) as u8).collect()
}

pub fn take_apart(e: &mut Emit, parts: &[Value]) -> Option<Parts> {
    let ty = e.f.ty(parts[0]);
    let s = shape(parts.len(), ty.lanes(), ty.scalar_bytes())?;
    weave(e, parts, &apart_bits(&s))
}

pub fn join(e: &mut Emit, parts: &[Value]) -> Option<Parts> {
    let ty = e.f.ty(parts[0]);
    let s = shape(parts.len(), ty.lanes(), ty.scalar_bytes())?;
    weave(e, parts, &joined_bits(&s))
}

pub fn turns(lanes: u32, bytes: u32) -> bool {
    matches!(lanes, 4 | 8) && shape(lanes as usize, lanes, bytes).is_some()
}

pub fn transpose(e: &mut Emit, parts: &[Value]) -> Option<Parts> {
    debug_assert_eq!(parts.len() as u32, e.f.ty(parts[0]).lanes());
    join(e, parts)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn networks_are_as_short_as_the_cost_model_says() {
        for bytes in [1u32, 2, 4, 8] {
            for (whole, parts) in [(16u32, 2usize), (16, 4), (32, 2), (32, 4)] {
                let s = shape(parts, whole / bytes, bytes).unwrap();
                for apart in [true, false] {
                    let want = if apart { apart_bits(&s) } else { joined_bits(&s) };
                    let (path, _) = s.route(&want).unwrap();
                    assert_eq!(Some(path.len() as u32), stages(parts as u32, bytes, whole, apart), "{parts} vectors of {whole} bytes, {bytes} bytes each, apart: {apart}");
                }
            }
        }
    }
}
