use crate::model::tree::{IntTy, Mode, Ty};
use crate::model::value::Value;
use dream_ir::TrapCode;

pub struct Helper {
    pub text: &'static str,
    pub name: &'static str,
    pub params: fn() -> Vec<(Mode, Ty)>,
    pub ret: fn() -> Ty,
    pub allocates: bool,
    pub run: fn(&mut Vec<Value>) -> Result<Value, TrapCode>,
}

fn u64s() -> Ty {
    Ty::Slice(Box::new(Ty::U64))
}
fn ints(v: &Value) -> Vec<i128> {
    v.items().iter().map(Value::int).collect()
}
fn list(items: impl IntoIterator<Item = i128>) -> Value {
    Value::List(items.into_iter().map(Value::Int).collect())
}
fn count(n: usize) -> Value {
    Value::Int(n as i128)
}
const U64: IntTy = IntTy::U64;

pub static HELPERS: &[Helper] = &[
    Helper {
        name: "bounded_sum",
        text: "fn element<T>(xs: [T], i: usize) -> T
    requires i < xs.len
{
    xs[i]
}

fn bounded_sum(xs: [u64], upto: usize) -> u64 {
    var total = 0u64
    for i in 0..xs.len {
        if i >= upto { break }
        total +%= element(xs, i)
    }
    if upto < xs.len { total +%= element(xs, upto) }
    total
}",
        params: || vec![(Mode::Read, u64s()), (Mode::Read, Ty::USIZE)],
        ret: || Ty::U64,
        allocates: false,
        run: |v| {
            let upto = v[1].int().min(1 << 40) as usize;
            Ok(Value::Int(U64.wrap(ints(&v[0]).iter().take(upto + 1).sum())))
        },
    },
    Helper {
        name: "bucketed",
        text: "fn bucket(x: u64, n: u64) -> u64
    requires n > 0
    ensures result < n
{
    x % n
}

fn bucketed(xs: [u64]) -> [u64; 8] {
    var counts = [0u64; 8]
    for x in xs {
        let b = bucket(x, 8)
        counts[b as usize] += 1
    }
    counts
}",
        params: || vec![(Mode::Read, u64s())],
        ret: || Ty::Array(Box::new(Ty::U64), 8),
        allocates: false,
        run: |v| {
            let xs = ints(&v[0]);
            Ok(list((0..8).map(|b| xs.iter().filter(|x| *x % 8 == b).count() as i128)))
        },
    },
    Helper {
        name: "partition_point",
        text: "fn partition_point(xs: [u64], key: u64) -> usize
    ensures result <= xs.len
{
    var lo = 0usize
    var hi = xs.len
    while lo < hi
        invariant lo <= hi
        invariant hi <= xs.len
        decreases hi - lo
    {
        let mid = lo + (hi - lo) / 2
        if xs[mid] < key { lo = mid + 1 } else { hi = mid }
    }
    lo
}",
        params: || vec![(Mode::Read, u64s()), (Mode::Read, Ty::U64)],
        ret: || Ty::USIZE,
        allocates: false,
        run: |v| {
            let (xs, key) = (ints(&v[0]), v[1].int());
            let (mut lo, mut hi) = (0, xs.len());
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                if xs[mid] < key { lo = mid + 1 } else { hi = mid }
            }
            Ok(count(lo))
        },
    },
    Helper {
        name: "insertion_sort",
        text: "fn insertion_sort(mut xs: [u64]) -> usize {
    var moves = 0usize
    for i in 1..xs.len {
        var j = i
        while j > 0 && xs[j - 1] > xs[j]
            invariant j < xs.len
        {
            xs.swap(j - 1, j)
            j -= 1
            moves += 1
        }
    }
    moves
}",
        params: || vec![(Mode::Mut, u64s())],
        ret: || Ty::USIZE,
        allocates: false,
        run: |v| {
            let xs = ints(&v[0]);
            let moves = (0..xs.len()).map(|i| xs[..i].iter().filter(|x| **x > xs[i]).count()).sum();
            v[0].items_mut().sort_by(Value::compare);
            Ok(count(moves))
        },
    },
    Helper {
        name: "ticket_trail",
        text: "linear struct Ticket {
    id: u64
}
struct Refused {
    id: u64
}

fn issue(id: u64, mut open: u32) -> Ticket
    fails Refused
{
    if id % 5 == 0 { fail Refused { id } }
    open += 1
    Ticket { id }
}

fn redeem(move t: Ticket, mut open: u32) -> u64 {
    let Ticket { id } = move t
    open -= 1
    id
}

fn ticket_trail(ids: [u64]) -> u64 {
    var open = 0u32
    var trail = 7u64
    for id in ids {
        let t = issue(id, mut open) catch {
            Refused { id } => { trail = trail *% 31 +% id; continue }
        }
        if id % 2 == 0 {
            trail = trail *% 33 +% redeem(move t, mut open)
            continue
        }
        let kept = move t
        trail +%= open as u64
        trail ^= redeem(move kept, mut open)
    }
    trail +% open as u64
}",
        params: || vec![(Mode::Read, u64s())],
        ret: || Ty::U64,
        allocates: false,
        run: |v| {
            let mut trail = 7i128;
            for id in ints(&v[0]) {
                trail = match id {
                    id if id % 5 == 0 => U64.wrap(trail * 31 + id),
                    id if id % 2 == 0 => U64.wrap(trail * 33 + id),
                    id => U64.wrap(trail + 1) ^ id,
                };
            }
            Ok(Value::Int(trail))
        },
    },
    Helper {
        name: "nested_arenas",
        text: "fn nested_arenas(xs: [u64]) -> u64 {
    var total = 0u64
    for round in 0..3u64 {
        provide Alloc = Arena(256)
        var kept: Vec<Vec<u64>> = []
        for x in xs {
            var row: Vec<u64> = []
            for k in 0..x % 7 { row.push(k *% x +% round) }
            kept.push(move row)
        }
        for row in kept { total = total *% 3 +% row.iter().fold(row.len as u64, |a, b| a +% b) }
    }
    total
}",
        params: || vec![(Mode::Read, u64s())],
        ret: || Ty::U64,
        allocates: false,
        run: |v| {
            let xs = ints(&v[0]);
            let mut total = 0i128;
            for round in 0..3 {
                for x in &xs {
                    let row: Vec<i128> = (0..x % 7).map(|k| U64.wrap(k * x + round)).collect();
                    total = U64.wrap(U64.wrap(total * 3) + row.len() as i128 + row.iter().sum::<i128>());
                }
            }
            Ok(Value::Int(total))
        },
    },
    Helper {
        name: "tabulated",
        text: "comptime fn squares_table() -> [u64; 16] {
    var t = [0u64; 16]
    for i in 0..16usize { t[i] = (i * i + 1) as u64 }
    t
}

const SQUARES: [u64; 16] = comptime squares_table()

macro twice(input: Tokens) -> Code
    fails MacroError
{
    var p = Parser.new(input)
    let e = p.expr()?
    quote { ($e) +% ($e) }
}

fn tabulated(x: u64) -> u64 {
    let i = (x & 15) as usize
    twice! { SQUARES[i] ^ x }
}",
        params: || vec![(Mode::Read, Ty::U64)],
        ret: || Ty::U64,
        allocates: false,
        run: |v| {
            let x = v[0].int();
            let i = x & 15;
            Ok(Value::Int(U64.wrap(2 * ((i * i + 1) ^ x))))
        },
    },
    Helper {
        name: "tree_shape",
        text: "enum Tree {
    Leaf
    Node { key: u64, kids: Vec<Tree> }
}

fn grow(mut t: Tree, key: u64)
    needs Alloc
{
    if t is Leaf {
        t = Node { key, kids: [Leaf, Leaf] }
        return
    }
    match mut t {
        Leaf => {}
        Node { key: here, kids } => {
            if key < here { grow(mut kids[0], key) } else if key > here { grow(mut kids[1], key) }
        }
    }
}

fn visit(t: Tree, depth: u64, mut out: Vec<u64>)
    needs Alloc
{
    if t is Node { key, kids } {
        visit(kids[0], depth + 1, mut out)
        out.push(key *% 8 +% depth)
        visit(kids[1], depth + 1, mut out)
    }
}

fn tree_shape(xs: [u64]) -> Vec<u64>
    needs Alloc
{
    var t = Leaf
    for x in xs { grow(mut t, x) }
    var out: Vec<u64> = []
    visit(t, 0, mut out)
    out
}",
        params: || vec![(Mode::Read, u64s())],
        ret: || Ty::U64.vec(),
        allocates: true,
        run: |v| {
            let mut nodes: Vec<(i128, i128)> = vec![];
            for x in ints(&v[0]) {
                let (mut low, mut high) = (-1, 1 << 64);
                let mut depth = 0;
                let mut seen = false;
                for (key, _) in nodes.iter().filter(|n| n.0 != x) {
                    if *key > low && *key < high && !seen {
                        if x < *key { high = *key } else { low = *key }
                        depth += 1;
                    }
                }
                seen |= nodes.iter().any(|n| n.0 == x);
                if !seen {
                    nodes.push((x, depth));
                }
            }
            nodes.sort();
            Ok(list(nodes.into_iter().map(|(k, d)| U64.wrap(k * 8 + d))))
        },
    },
    Helper {
        name: "wave",
        text: "fn wave(xs: [f64], steps: usize) -> u64 {
    var a = [0.0; 24]
    for i in 0..24usize { a[i] = if i < xs.len { xs[i] } else { i as f64 * 0.25 } }
    for _ in 0..steps & 15 {
        var b = a
        for i in 1..23usize { b[i] = a[i - 1] * 0.25 + a[i] * 0.5 + a[i + 1] * 0.25 }
        a = b
    }
    var h = 0u64
    for x in a { h = h *% 31 +% if x.is_nan() { 1 } else { x.to_bits() } }
    h
}",
        params: || vec![(Mode::Read, Ty::Slice(Box::new(Ty::Float))), (Mode::Read, Ty::USIZE)],
        ret: || Ty::U64,
        allocates: false,
        run: |v| {
            let xs: Vec<f64> = v[0].items().iter().map(Value::float).collect();
            let mut a: Vec<f64> = (0..24).map(|i| xs.get(i).copied().unwrap_or(i as f64 * 0.25)).collect();
            for _ in 0..v[1].int() & 15 {
                let mut b = a.clone();
                for i in 1..23 {
                    b[i] = a[i - 1] * 0.25 + a[i] * 0.5 + a[i + 1] * 0.25;
                }
                a = b;
            }
            let h = a.iter().fold(0u64, |h, x| h.wrapping_mul(31).wrapping_add(if x.is_nan() { 1 } else { x.to_bits() }));
            Ok(Value::Int(h as i128))
        },
    },
    Helper {
        name: "smallest_gap",
        text: "fn smallest_gap(xs: [i32]) -> Option<u32> {
    var best: Option<u32> = None
    for i in 0..xs.len {
        for j in i + 1..xs.len {
            let gap = xs[i].abs_diff(xs[j]) as u32
            best = match best {
                Some(b) if b <= gap => Some(b)
                _ => Some(gap)
            }
        }
    }
    best
}",
        params: || vec![(Mode::Read, Ty::Slice(Box::new(Ty::Int(IntTy::I32))))],
        ret: || Ty::U32.option(),
        allocates: false,
        run: |v| {
            let xs = ints(&v[0]);
            let gaps = (0..xs.len()).flat_map(|i| xs[i + 1..].iter().map(|y| (xs[i] - y).abs()).collect::<Vec<_>>());
            Ok(Value::option(gaps.min().map(Value::Int)))
        },
    },
];
