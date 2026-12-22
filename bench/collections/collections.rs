use std::collections::{BTreeMap, BinaryHeap, HashMap, VecDeque};
use std::cmp::Reverse;
use std::hash::{BuildHasherDefault, Hasher};
use std::time::Instant;

const BUDGET: u128 = 700;

struct Mixer(u64);
impl Mixer {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ z >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ z >> 31
    }
}

#[derive(Default)]
struct Folded(u64);
fn folded(a: u64, b: u64) -> u64 {
    let wide = a as u128 * b as u128;
    wide as u64 ^ (wide >> 64) as u64
}
impl Hasher for Folded {
    fn write(&mut self, bytes: &[u8]) {
        let n = bytes.len();
        let word = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
        let half = |at: usize| u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as u64;
        let (a, b) = if n >= 8 {
            let mut at = 0;
            while n - at > 16 {
                self.0 = folded(word(at) ^ self.0, word(at + 8) ^ 0x8bb8_4b93_962e_acc9);
                at += 16;
            }
            (word(if n >= 16 { n - 16 } else { 0 }), word(n - 8))
        } else if n >= 4 {
            (half(0), half(n - 4))
        } else if n > 0 {
            (bytes[0] as u64 | (bytes[n / 2] as u64) << 8, bytes[n - 1] as u64)
        } else {
            (0, 0)
        };
        self.0 = folded(a ^ self.0, b ^ 0x8bb8_4b93_962e_acc9);
    }
    fn write_u8(&mut self, x: u8) {
        self.0 ^= x as u64;
    }
    fn write_u64(&mut self, x: u64) {
        self.0 = folded(self.0 ^ x ^ 0x9e37_79b9_7f4a_7c15, 0x8bb8_4b93_962e_acc9);
    }
    fn finish(&self) -> u64 {
        self.0
    }
}
type Map<K, V> = HashMap<K, V, BuildHasherDefault<Folded>>;

struct Report {
    best: Vec<u128>,
    at: usize,
    sink: u64,
    done: bool,
}

fn measure<S>(r: &mut Report, name: &str, n: usize, prepare: impl Fn() -> S, run: impl Fn(&mut S) -> u64) {
    let batch = (2048 / n).max(1);
    let mut states: Vec<S> = (0..batch).map(|_| prepare()).collect();
    let start = Instant::now();
    for s in &mut states {
        r.sink ^= run(s);
    }
    let took = start.elapsed().as_nanos();
    if r.at == r.best.len() {
        r.best.push(took);
    }
    r.best[r.at] = r.best[r.at].min(took);
    if r.done {
        println!("{name} {n} {:.3}", r.best[r.at] as f64 / (batch * n) as f64);
    }
    r.at += 1;
}

fn group(filter: &str, name: &str, n: usize, cases: impl Fn(&mut Report, usize)) -> u64 {
    if !name.contains(filter) {
        return 0;
    }
    let mut r = Report { best: vec![], at: 0, sink: 0, done: false };
    let start = Instant::now();
    let mut rounds = 0;
    while !r.done {
        rounds += 1;
        r.done = rounds >= 3 && start.elapsed().as_millis() >= BUDGET;
        r.at = 0;
        cases(&mut r, n);
    }
    r.sink
}

fn numbers(n: usize) -> Vec<u64> {
    let mut m = Mixer(1);
    (0..n).map(|_| m.next()).collect()
}
fn words(n: usize) -> Vec<String> {
    let mut m = Mixer(1);
    (0..n).map(|_| format!("key{}", m.next() >> 24)).collect()
}
fn number_map(n: usize) -> Map<u64, u64> {
    let mut m = Map::default();
    for x in numbers(n) {
        m.insert(x, x);
    }
    m
}
fn number_tree(n: usize) -> BTreeMap<u64, u64> {
    let mut m = BTreeMap::new();
    for x in numbers(n) {
        m.insert(x, x);
    }
    m
}

fn vectors(r: &mut Report, n: usize) {
    measure(r, "vec.push", n, || 0, |_| {
        let mut v = Vec::new();
        for i in 0..n {
            v.push(i as u64);
        }
        v[n - 1]
    });
    measure(r, "vec.sum", n, || numbers(n), |v| v.iter().fold(0u64, |a, x| a.wrapping_add(*x)));
    measure(r, "vec.retain", n, || numbers(n), |v| {
        v.retain(|x| x & 1 == 0);
        v.len() as u64
    });
    measure(r, "vec.pop", n, || numbers(n), |v| {
        let mut sum = 0u64;
        while let Some(x) = v.pop() {
            sum = sum.wrapping_add(x);
        }
        sum
    });
}

fn sorting(r: &mut Report, n: usize) {
    measure(r, "sort.u64", n, || numbers(n), |v| { v.sort(); v[n / 2] });
    measure(r, "sort.u32", n, || numbers(n).iter().map(|x| *x as u32).collect::<Vec<_>>(), |v| { v.sort(); v[n / 2] as u64 });
    measure(r, "sort.few", n, || numbers(n).iter().map(|x| x % 16).collect::<Vec<_>>(), |v| { v.sort(); v[n / 2] });
    measure(r, "sort.ascending", n, || (0..n as u64).collect::<Vec<_>>(), |v| { v.sort(); v[n / 2] });
    measure(r, "sort.descending", n, || (0..n as u64).rev().collect::<Vec<_>>(), |v| { v.sort(); v[n / 2] });
    measure(r, "sort.runs", n, || (0..n as u64).map(|i| i * 16 % n as u64).collect::<Vec<_>>(), |v| { v.sort(); v[n / 2] });
    measure(r, "sort.pair", n, || numbers(n).iter().map(|x| (x % 1024, *x)).collect::<Vec<_>>(), |v| { v.sort(); v[n / 2].1 });
    measure(r, "sort.string", n, || words(n), |v| { v.sort(); v[n / 2].len() as u64 });
    measure(r, "sort.key", n, || numbers(n).iter().map(|x| (*x, *x)).collect::<Vec<_>>(), |v| { v.sort_by_key(|p| p.0); v[n / 2].1 });
    measure(r, "sort.f64", n, || numbers(n).iter().map(|x| *x as f64).collect::<Vec<_>>(), |v| { v.sort_by(|a, b| a.total_cmp(b)); v[n / 2] as u64 });
    measure(r, "unstable.u64", n, || numbers(n), |v| { v.sort_unstable(); v[n / 2] });
    measure(r, "unstable.pair", n, || numbers(n).iter().map(|x| (x % 1024, *x)).collect::<Vec<_>>(), |v| { v.sort_unstable(); v[n / 2].1 });
    measure(r, "unstable.string", n, || words(n), |v| { v.sort_unstable(); v[n / 2].len() as u64 });
    measure(r, "select.u64", n, || numbers(n), |v| { v.select_nth_unstable(n / 2); v[n / 2] });
    measure(r, "search.u64", n, || { let mut v = numbers(n); v.sort(); (v, numbers(n)) }, |p| {
        p.1.iter().map(|x| p.0.partition_point(|y| y < x) as u64).fold(0, u64::wrapping_add)
    });
}

fn maps(r: &mut Report, n: usize) {
    measure(r, "map.insert", n, || numbers(n), |v| {
        let mut m: Map<u64, u64> = Map::default();
        for x in v.iter() {
            m.insert(*x, *x);
        }
        m.len() as u64
    });
    measure(r, "map.hit", n, || (number_map(n), numbers(n)), |p| p.1.iter().fold(0u64, |a, x| a.wrapping_add(*p.0.get(x).unwrap_or(&0))));
    measure(r, "map.miss", n, || (number_map(n), numbers(n)), |p| p.1.iter().fold(0u64, |a, x| a.wrapping_add(p.0.contains_key(&(x + 1)) as u64)));
    measure(r, "map.iterate", n, || number_map(n), |m| m.iter().fold(0u64, |a, (k, v)| a.wrapping_add(k ^ v << 1)));
    measure(r, "map.remove", n, || (number_map(n), numbers(n)), |p| {
        let mut sum = 0u64;
        for x in &p.1 {
            sum = sum.wrapping_add(p.0.remove(x).unwrap_or(0));
        }
        sum
    });
    measure(r, "map.word", n, || (words(n).into_iter().map(|w| (w, 1u64)).collect::<Map<String, u64>>(), words(n)), |p| {
        p.1.iter().fold(0u64, |a, w| a.wrapping_add(*p.0.get(w).unwrap_or(&0)))
    });
}

fn trees(r: &mut Report, n: usize) {
    measure(r, "btree.insert", n, || numbers(n), |v| {
        let mut m = BTreeMap::new();
        for x in v.iter() {
            m.insert(*x, *x);
        }
        let len = m.len() as u64;
        std::mem::forget(m);
        len
    });
    measure(r, "btree.append", n, || 0, |_| {
        let mut m = BTreeMap::new();
        for x in 0..n as u64 {
            m.insert(x, x);
        }
        let len = m.len() as u64;
        std::mem::forget(m);
        len
    });
    measure(r, "btree.get", n, || (number_tree(n), numbers(n)), |p| p.1.iter().fold(0u64, |a, x| a.wrapping_add(*p.0.get(x).unwrap_or(&0))));
    measure(r, "btree.iterate", n, || number_tree(n), |m| m.iter().fold(0u64, |a, (k, v)| a.wrapping_add(k ^ v << 1)));
    measure(r, "btree.remove", n, || (number_tree(n), numbers(n)), |p| {
        let mut sum = 0u64;
        for x in &p.1 {
            sum = sum.wrapping_add(p.0.remove(x).unwrap_or(0));
        }
        sum
    });
    measure(r, "btree.word", n, || (words(n).into_iter().map(|w| (w, 1u64)).collect::<BTreeMap<String, u64>>(), words(n)), |p| {
        p.1.iter().fold(0u64, |a, w| a.wrapping_add(*p.0.get(w).unwrap_or(&0)))
    });
}

fn queues(r: &mut Report, n: usize) {
    measure(r, "heap.push", n, || numbers(n), |v| {
        let mut h = BinaryHeap::new();
        for x in v.iter() {
            h.push(Reverse(*x));
        }
        h.peek().unwrap().0
    });
    measure(r, "heap.pop", n, || BinaryHeap::from(numbers(n).into_iter().map(Reverse).collect::<Vec<_>>()), |h| {
        let mut sum = 0u64;
        while let Some(x) = h.pop() {
            sum = sum.wrapping_mul(3).wrapping_add(x.0);
        }
        sum
    });
    measure(r, "deque.cycle", n, || VecDeque::from(numbers(n)), |d| {
        let mut sum = 0u64;
        for _ in 0..n {
            let x = d.pop_front().unwrap_or(0);
            sum = sum.wrapping_add(x);
            d.push_back(x ^ sum);
        }
        sum
    });
    measure(r, "deque.iterate", n, || VecDeque::from(numbers(n)), |d| d.iter().fold(0u64, |a, x| a.wrapping_add(*x)));
    let bits = || {
        let mut b = vec![0u64; n.div_ceil(64)];
        for x in numbers(n) {
            let i = (x % n as u64) as usize;
            b[i / 64] |= 1 << (i % 64);
        }
        b
    };
    measure(r, "bits.count", n, bits, |b| b.iter().map(|w| w.count_ones() as u64).sum());
    measure(r, "bits.iterate", n, bits, |b| {
        let mut sum = 0u64;
        for (i, word) in b.iter().enumerate() {
            let mut w = *word;
            while w != 0 {
                sum = sum.wrapping_add(i as u64 * 64 + w.trailing_zeros() as u64);
                w &= w - 1;
            }
        }
        sum
    });
}

fn main() {
    let filter = std::env::args().nth(1).unwrap_or_default();
    let mut sink = 0;
    for n in [16, 1000, 30000, 1000000] {
        sink ^= group(&filter, "vectors", n, vectors);
        sink ^= group(&filter, "sorting", n, sorting);
        sink ^= group(&filter, "maps", n, maps);
        sink ^= group(&filter, "trees", n, trees);
        sink ^= group(&filter, "queues", n, queues);
    }
    println!("sink {}", sink != 1);
}
