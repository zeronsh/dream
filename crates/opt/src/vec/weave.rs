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

fn any_lane(parts: u32, lanes: u32, bytes: u32) -> bool {
    parts.is_power_of_two() && parts > 1 && lanes >= 2 && lanes * bytes == 64
}

fn halves(e: &mut Emit, a: Value, b: Value, mask: impl Fn(u32, u32) -> u32) -> [Value; 2] {
    let lanes = e.f.ty(a).lanes();
    [0, 1].map(|side| e.shuffle(a, b, (0..lanes).map(|k| mask(side, k) as u8).collect()))
}

fn part_by_halves(e: &mut Emit, parts: &[Value]) -> Parts {
    if parts.len() == 1 {
        return parts.to_vec();
    }
    let split: Vec<[Value; 2]> = parts.chunks(2).map(|c| halves(e, c[0], c[1], |side, k| 2 * k + side)).collect();
    let [even, odd] = [0, 1].map(|side| part_by_halves(e, &split.iter().map(|s| s[side]).collect::<Parts>()));
    even.into_iter().zip(odd).flat_map(|(x, y)| [x, y]).collect()
}

fn join_by_halves(e: &mut Emit, parts: &[Value]) -> Parts {
    if parts.len() == 1 {
        return parts.to_vec();
    }
    let lanes = e.f.ty(parts[0]).lanes();
    let [even, odd] = [0, 1].map(|side| join_by_halves(e, &parts.iter().skip(side).step_by(2).copied().collect::<Parts>()));
    even.into_iter().zip(odd).flat_map(|(x, y)| halves(e, x, y, |side, k| k / 2 + side * lanes / 2 + k % 2 * lanes)).collect()
}

struct Slots {
    lanes: u32,
    each: u32,
}

impl Slots {
    fn of(factor: u32, lanes: u32, bytes: u32) -> Option<Slots> {
        let each = if bytes < 4 { 16 / bytes } else { lanes };
        (matches!(factor, 3 | 5 | 7) && (matches!(lanes * bytes, 16 | 32) || lanes * bytes == 64 && bytes >= 4)).then_some(Slots { lanes, each })
    }
    fn mask(&self, f: impl Fn(u32) -> u32) -> Vec<u8> {
        (0..self.lanes).map(|k| (k / self.each * self.each + f(k % self.each)) as u8).collect()
    }
    fn blend(&self, e: &mut Emit, parts: &[Value], from: impl Fn(u32) -> u32) -> Value {
        (1..parts.len() as u32).fold(parts[0], |acc, r| if (0..self.each).any(|s| from(s) == r) { e.shuffle(acc, parts[r as usize], self.mask(|s| s + if from(s) == r { self.lanes } else { 0 })) } else { acc })
    }
    fn halves(&self, e: &mut Emit, parts: &[Value], low: impl Fn(u32) -> u32) -> Parts {
        let half = |q: u32, k: u32| q % 2 * self.each + k % self.each;
        (0..parts.len() as u32)
            .map(|r| {
                let (x, y) = (low(2 * r), low(2 * r + 1));
                e.shuffle(parts[x as usize / 2], parts[y as usize / 2], (0..self.lanes).map(|k| if k < self.each { half(x, k) } else { self.lanes + half(y, k) } as u8).collect())
            })
            .collect()
    }
    fn take_apart(&self, e: &mut Emit, parts: &[Value]) -> Parts {
        let (factor, n) = (parts.len() as u32, self.each);
        let rows = if n < self.lanes { self.halves(e, parts, |k| k / 2 + k % 2 * factor) } else { parts.to_vec() };
        (0..factor)
            .map(|m| {
                let own = |s: u32| (0..factor).find(|r| (r * n + s) % factor == m).unwrap();
                let x = self.blend(e, &rows, own);
                e.shuffle(x, x, self.mask(|t| (m + t * factor) % n))
            })
            .collect()
    }
    fn join(&self, e: &mut Emit, parts: &[Value]) -> Parts {
        let (factor, n) = (parts.len() as u32, self.each);
        let turned: Parts = parts.iter().zip(0..).map(|(x, m)| e.shuffle(*x, *x, self.mask(|s| (0..n).find(|t| (m + t * factor) % n == s).unwrap()))).collect();
        let rows: Parts = (0..factor).map(|r| self.blend(e, &turned, |s| (r * n + s) % factor)).collect();
        if n < self.lanes { self.halves(e, &rows, |q| q % factor * 2 + q / factor) } else { rows }
    }
}

pub fn stages(parts: u32, bytes: u32, whole: u32, apart: bool) -> Option<u32> {
    if let Some(s) = Slots::of(parts, whole / bytes, bytes) {
        return Some(parts + (s.each < s.lanes) as u32);
    }
    if whole == 64 {
        return any_lane(parts, whole / bytes, bytes).then(|| parts.trailing_zeros());
    }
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
    if any_lane(parts.len() as u32, ty.lanes(), ty.scalar_bytes()) {
        return Some(part_by_halves(e, parts));
    }
    if let Some(s) = Slots::of(parts.len() as u32, ty.lanes(), ty.scalar_bytes()) {
        return Some(s.take_apart(e, parts));
    }
    let s = shape(parts.len(), ty.lanes(), ty.scalar_bytes())?;
    weave(e, parts, &apart_bits(&s))
}

pub fn join(e: &mut Emit, parts: &[Value]) -> Option<Parts> {
    let ty = e.f.ty(parts[0]);
    if any_lane(parts.len() as u32, ty.lanes(), ty.scalar_bytes()) {
        return Some(join_by_halves(e, parts));
    }
    if let Some(s) = Slots::of(parts.len() as u32, ty.lanes(), ty.scalar_bytes()) {
        return Some(s.join(e, parts));
    }
    let s = shape(parts.len(), ty.lanes(), ty.scalar_bytes())?;
    weave(e, parts, &joined_bits(&s))
}

pub fn turns(lanes: u32, bytes: u32) -> bool {
    matches!(lanes, 4 | 8) && (any_lane(lanes, lanes, bytes) || shape(lanes as usize, lanes, bytes).is_some())
}

pub fn transpose(e: &mut Emit, parts: &[Value]) -> Option<Parts> {
    debug_assert_eq!(parts.len() as u32, e.f.ty(parts[0]).lanes());
    join(e, parts)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dream_base::Span;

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

    #[test]
    fn whole_registers_are_joined_and_taken_apart_by_halves() {
        for (bytes, count) in [(1u32, 2usize), (1, 4), (2, 4), (4, 4), (8, 8)] {
            let ty = Type::int_of_bytes(bytes);
            let lanes = 64 / bytes;
            let mut f = Function::default();
            let b = f.add_block();
            let mut e = Emit::new(&mut f, Span::default());
            let parts: Parts = (0..count as i64).map(|k| e.vconst(ty.vec(lanes), super::super::widen::steps_bytes(ty, lanes, k * lanes as i64, 1))).collect();
            let apart = take_apart(&mut e, &parts).unwrap();
            let again = join(&mut e, &apart).unwrap();
            e.append_to(b);
            let of = |v: Value| lanes_of(&f, v, bytes);
            for (m, v) in apart.iter().enumerate() {
                assert_eq!(of(*v), (0..lanes as usize).map(|k| ((m + k * count) as u64 & (u64::MAX >> (64 - 8 * bytes))) as u8).collect::<Vec<u8>>());
            }
            for (x, y) in parts.iter().zip(&again) {
                assert_eq!(of(*x), of(*y));
            }
        }
    }

    #[test]
    fn odd_numbers_of_vectors_are_joined_and_taken_apart() {
        for whole in [16u32, 32, 64] {
            for (bytes, count) in [(1u32, 3usize), (1, 5), (1, 7), (2, 3), (2, 5), (4, 3), (4, 7), (8, 3)].into_iter().filter(|(bytes, _)| whole < 64 || *bytes >= 4) {
                let ty = Type::int_of_bytes(bytes);
                let lanes = whole / bytes;
                let mut f = Function::default();
                let b = f.add_block();
                let mut e = Emit::new(&mut f, Span::default());
                let parts: Parts = (0..count as i64).map(|k| e.vconst(ty.vec(lanes), super::super::widen::steps_bytes(ty, lanes, k * lanes as i64, 1))).collect();
                let apart = take_apart(&mut e, &parts).unwrap();
                let again = join(&mut e, &apart).unwrap();
                e.append_to(b);
                for (m, v) in apart.iter().enumerate() {
                    assert_eq!(lanes_of(&f, *v, bytes), (0..lanes as usize).map(|k| (m + k * count) as u8).collect::<Vec<u8>>(), "{count} of {bytes} in {whole}");
                }
                for (x, y) in parts.iter().zip(&again) {
                    assert_eq!(lanes_of(&f, *x, bytes), lanes_of(&f, *y, bytes));
                }
            }
        }
    }

    fn lanes_of(f: &Function, v: Value, bytes: u32) -> Vec<u8> {
        match f.def_inst(v).unwrap() {
            Inst::Vconst(_, c) => f.consts[c].chunks(bytes as usize).map(|x| x[0]).collect(),
            Inst::Shuffle(a, b, m) => {
                let both = [lanes_of(f, a, bytes), lanes_of(f, b, bytes)].concat();
                f.consts[m].iter().map(|k| both[*k as usize]).collect()
            }
            op => panic!("{op:?}"),
        }
    }
}
