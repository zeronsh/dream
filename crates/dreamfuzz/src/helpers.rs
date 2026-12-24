use crate::model::tree::{IntTy, Mode, Ty};
use crate::model::value::Value;
use dream_ir::TrapCode;
use std::sync::LazyLock;

type Run = Box<dyn Fn(&mut Vec<Value>) -> Result<Value, TrapCode> + Send + Sync>;

pub struct Helper {
    pub text: String,
    pub name: String,
    pub params: fn() -> Vec<(Mode, Ty)>,
    pub ret: fn() -> Ty,
    pub allocates: bool,
    pub run: Run,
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

fn heap_order(xs: &[i128], at: usize, upto: i128, count: &mut i128, log: &mut Vec<i128>) -> bool {
    let Some(x) = xs.get(at) else { return true };
    let goes_on = *count < upto;
    if goes_on {
        log.push(x ^ 1);
        *count += 1;
    }
    let goes_on = goes_on && heap_order(xs, 2 * at + 1, upto, count, log) && heap_order(xs, 2 * at + 2, upto, count, log);
    log.push(*x);
    goes_on
}

static HELPERS: LazyLock<Vec<Helper>> = LazyLock::new(|| written().into_iter().chain(crate::laws::helpers()).collect());
pub static WRITTEN: LazyLock<usize> = LazyLock::new(|| written().len());

pub const MADE: usize = 1 << 30;

pub enum Found {
    Known(&'static Helper),
    Made(Box<Helper>),
}
impl std::ops::Deref for Found {
    type Target = Helper;
    fn deref(&self) -> &Helper {
        match self {
            Found::Known(h) => h,
            Found::Made(h) => h,
        }
    }
}
pub fn helper(h: usize) -> Found {
    match HELPERS.get(h) {
        Some(h) => Found::Known(h),
        None if h - HELPERS.len() < MADE => Found::Made(Box::new(crate::vectors::helper((h - HELPERS.len()) as u64))),
        None if h - HELPERS.len() < 2 * MADE => Found::Made(Box::new(crate::grids::helper((h - HELPERS.len() - MADE) as u64))),
        None if h - HELPERS.len() < 3 * MADE => Found::Made(Box::new(crate::records::helper((h - HELPERS.len() - 2 * MADE) as u64))),
        None if h - HELPERS.len() < 4 * MADE => Found::Made(Box::new(crate::strides::helper((h - HELPERS.len() - 3 * MADE) as u64))),
        None => Found::Made(Box::new(crate::corners::helper((h - HELPERS.len() - 4 * MADE) as u64))),
    }
}
pub fn known() -> usize {
    HELPERS.len()
}

fn written() -> Vec<Helper> {
    vec![
        Helper {
            name: "bounded_sum".into(),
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
}".into(),
            params: || vec![(Mode::Read, u64s()), (Mode::Read, Ty::USIZE)],
            ret: || Ty::U64,
            allocates: false,
            run: Box::new(|v| {
                let upto = v[1].int().min(1 << 40) as usize;
                Ok(Value::Int(U64.wrap(ints(&v[0]).iter().take(upto + 1).sum())))
            }),
        },
        Helper {
            name: "bucketed".into(),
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
}".into(),
            params: || vec![(Mode::Read, u64s())],
            ret: || Ty::Array(Box::new(Ty::U64), 8),
            allocates: false,
            run: Box::new(|v| {
                let xs = ints(&v[0]);
                Ok(list((0..8).map(|b| xs.iter().filter(|x| *x % 8 == b).count() as i128)))
            }),
        },
        Helper {
            name: "partition_point".into(),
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
}".into(),
            params: || vec![(Mode::Read, u64s()), (Mode::Read, Ty::U64)],
            ret: || Ty::USIZE,
            allocates: false,
            run: Box::new(|v| {
                let (xs, key) = (ints(&v[0]), v[1].int());
                let (mut lo, mut hi) = (0, xs.len());
                while lo < hi {
                    let mid = lo + (hi - lo) / 2;
                    if xs[mid] < key { lo = mid + 1 } else { hi = mid }
                }
                Ok(count(lo))
            }),
        },
        Helper {
            name: "insertion_sort".into(),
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
}".into(),
            params: || vec![(Mode::Mut, u64s())],
            ret: || Ty::USIZE,
            allocates: false,
            run: Box::new(|v| {
                let xs = ints(&v[0]);
                let moves = (0..xs.len()).map(|i| xs[..i].iter().filter(|x| **x > xs[i]).count()).sum();
                v[0].items_mut().sort_by(Value::compare);
                Ok(count(moves))
            }),
        },
        Helper {
            name: "ticket_trail".into(),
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
}".into(),
            params: || vec![(Mode::Read, u64s())],
            ret: || Ty::U64,
            allocates: false,
            run: Box::new(|v| {
                let mut trail = 7i128;
                for id in ints(&v[0]) {
                    trail = match id {
                        id if id % 5 == 0 => U64.wrap(trail * 31 + id),
                        id if id % 2 == 0 => U64.wrap(trail * 33 + id),
                        id => U64.wrap(trail + 1) ^ id,
                    };
                }
                Ok(Value::Int(trail))
            }),
        },
        Helper {
            name: "nested_arenas".into(),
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
}".into(),
            params: || vec![(Mode::Read, u64s())],
            ret: || Ty::U64,
            allocates: false,
            run: Box::new(|v| {
                let xs = ints(&v[0]);
                let mut total = 0i128;
                for round in 0..3 {
                    for x in &xs {
                        let row: Vec<i128> = (0..x % 7).map(|k| U64.wrap(k * x + round)).collect();
                        total = U64.wrap(U64.wrap(total * 3) + row.len() as i128 + row.iter().sum::<i128>());
                    }
                }
                Ok(Value::Int(total))
            }),
        },
        Helper {
            name: "tabulated".into(),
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
}".into(),
            params: || vec![(Mode::Read, Ty::U64)],
            ret: || Ty::U64,
            allocates: false,
            run: Box::new(|v| {
                let x = v[0].int();
                let i = x & 15;
                Ok(Value::Int(U64.wrap(2 * ((i * i + 1) ^ x))))
            }),
        },
        Helper {
            name: "tree_shape".into(),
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
}".into(),
            params: || vec![(Mode::Read, u64s())],
            ret: || Ty::U64.vec(),
            allocates: true,
            run: Box::new(|v| {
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
            }),
        },
        Helper {
            name: "wave".into(),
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
}".into(),
            params: || vec![(Mode::Read, Ty::Slice(Box::new(Ty::Float))), (Mode::Read, Ty::USIZE)],
            ret: || Ty::U64,
            allocates: false,
            run: Box::new(|v| {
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
            }),
        },
        Helper {
            name: "smallest_gap".into(),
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
}".into(),
            params: || vec![(Mode::Read, Ty::Slice(Box::new(Ty::Int(IntTy::I32))))],
            ret: || Ty::U32.option(),
            allocates: false,
            run: Box::new(|v| {
                let xs = ints(&v[0]);
                let gaps = (0..xs.len()).flat_map(|i| xs[i + 1..].iter().map(|y| (xs[i] - y).abs()).collect::<Vec<_>>());
                Ok(Value::option(gaps.min().map(Value::Int)))
            }),
        },
        Helper {
            name: "heap_walk".into(),
            text: "service Note { fn note(n: u64) }

struct Noted { all: mut Vec<u64> }

impl Note for Noted {
    fn note(mut self, n: u64)
        needs Alloc
    {
        self.all.push(n)
    }
}

fn heap_order(xs: [u64], at: usize) -> Iter<u64>
    needs Alloc, Note
{
    if at >= xs.len { return }
    defer Note.note(xs[at])
    yield xs[at] ^ 1
    for x in heap_order(xs, 2 * at + 1) { yield x }
    for x in heap_order(xs, 2 * at + 2) { yield x }
}

fn heap_walk(xs: [u64], upto: usize) -> Vec<u64>
    needs Alloc
{
    var all: Vec<u64> = []
    {
        provide Note = Noted { all: mut all }
        for (i, x) in heap_order(xs, 0).enumerate() {
            if i >= upto { break }
            Note.note(x)
        }
    }
    all
}".into(),
            params: || vec![(Mode::Read, u64s()), (Mode::Read, Ty::USIZE)],
            ret: || Ty::U64.vec(),
            allocates: true,
            run: Box::new(|v| {
                let (xs, upto) = (ints(&v[0]), v[1].int());
                let (mut log, mut count) = (vec![], 0);
                heap_order(&xs, 0, upto, &mut count, &mut log);
                Ok(list(log))
            }),
        },
        Helper {
            name: "spots_seen".into(),
            text: "@derive(Eq, Hash, Debug)
struct Spot { row: u8, tall: bool, name: str, bend: Option<i16> }

fn spot_of(x: u32) -> Spot {
    let name = match x % 5 {
        0 => \"\"
        1 => \"one\"
        2 => \"a name of more than sixteen bytes\"
        _ => \"rest\"
    }
    Spot { row: (x % 7) as u8, tall: x % 3 == 0, name, bend: if x % 4 == 0 { None } else { Some((x % 2) as i16 - 1) } }
}

fn spots_seen(xs: [u32]) -> Vec<usize>
    needs Alloc
{
    var seen: Map<Spot, usize> = Map.new()
    for x in xs {
        let before = seen.get(spot_of(x)) else { 0 }
        seen.insert(spot_of(x), before + 1)
    }
    var all: Vec<usize> = [seen.len]
    for x in xs { all.push(seen.get(spot_of(x)) else { 99 }) }
    all
}".into(),
            params: || vec![(Mode::Read, Ty::Slice(Box::new(Ty::U32)))],
            ret: || Ty::USIZE.vec(),
            allocates: true,
            run: Box::new(|v| {
                let spot = |x: i128| (x % 7, x % 3 == 0, (x % 5).min(3), if x % 4 == 0 { None } else { Some(x % 2) });
                let seen: Vec<_> = ints(&v[0]).into_iter().map(spot).collect();
                let kinds = (0..seen.len()).filter(|i| !seen[..*i].contains(&seen[*i])).count();
                let counts = seen.iter().map(|s| seen.iter().filter(|t| *t == s).count());
                Ok(list(std::iter::once(kinds).chain(counts).map(|n| n as i128)))
            }),
        },
        Helper {
            name: "run_steps".into(),
            text: "fn run_all(steps: [move fn(u64) -> u64], start: u64) -> u64 {
    var x = start
    for s in steps { x = s(x) }
    x
}

fn run_steps(start: u64, kinds: [u64]) -> u64
    needs Alloc
{
    var steps: Vec<move fn(u64) -> u64> = []
    for k in kinds {
        let text = \"{k}\"
        match k % 4 {
            0 => steps.push(move |x| x ^ k)
            1 => {
                let own = text.to_string()
                steps.push(move |x| x *% 31 +% own.len as u64)
            }
            2 => {
                let parts = [k, k >> 7, 3]
                steps.push(move |x| x +% parts[(x % 3) as usize])
            }
            _ => steps.push(move |x| x.rotate_left(9))
        }
    }
    let once = run_all(steps, start)
    run_all(steps, once)
}".into(),
            params: || vec![(Mode::Read, Ty::U64), (Mode::Read, u64s())],
            ret: || Ty::U64,
            allocates: true,
            run: Box::new(|v| {
                let mut x = v[0].int() as u64;
                for k in ints(&v[1]).repeat(2) {
                    let k = k as u64;
                    x = match k % 4 {
                        0 => x ^ k,
                        1 => x.wrapping_mul(31).wrapping_add(k.to_string().len() as u64),
                        2 => x.wrapping_add([k, k >> 7, 3][(x % 3) as usize]),
                        _ => x.rotate_left(9),
                    };
                }
                Ok(Value::Int(x as i128))
            }),
        },
        Helper {
            name: "named_steps".into(),
            text: "struct Step<F> { body: F, name: String, runs: u64 }

impl<F: move fn(u64) -> u64> Step<F> {
    fn run(mut self, x: u64) -> u64 {
        self.runs += 1
        (self.body)(x) ^ self.name.len as u64
    }
}

fn step<F: move fn(u64) -> u64>(name: str, move body: F) -> Step<F>
    needs Alloc
{
    Step { move body, name: name.to_string(), runs: 0 }
}

fn again<F: move fn(u64) -> u64>(body: F, times: usize, start: u64) -> u64 {
    var x = start
    for _ in 0..times { x = body(x) }
    x
}

fn joined<F: move fn(u64) -> u64, G: move fn(u64) -> u64>(move first: F, move last: G, xs: [u64]) -> Vec<u64>
    needs Alloc
{
    xs.iter().map(|x| last(first(x))).collect()
}

fn named_steps(xs: [u64], by: u64) -> Vec<u64>
    needs Alloc
{
    let own = xs.to_vec()
    var looked = step(\"looked\", move |x| if own.len == 0 { x } else { x *% 31 +% own[(x % own.len as u64) as usize] })
    let wide = (by, by >> 3, [by ^ 5; 3])
    var mixed = step(\"m\", move |x| (x +% wide.0).rotate_left(7) ^ wide.2[(x % 3) as usize])
    var all: Vec<u64> = []
    for x in xs { all.push(looked.run(mixed.run(x))) }
    all.push(again(move |x| x *% 3 +% by, xs.len & 7, by))
    let text = \"{by}\".to_string()
    for x in joined(move |x| x +% text.len as u64, move |x| x ^ wide.1, xs) { all.push(x) }
    all.push(looked.runs << 32 | mixed.runs)
    all
}".into(),
            params: || vec![(Mode::Read, u64s()), (Mode::Read, Ty::U64)],
            ret: || Ty::U64.vec(),
            allocates: true,
            run: Box::new(|v| {
                let own: Vec<u64> = ints(&v[0]).into_iter().map(|x| x as u64).collect();
                let by = v[1].int() as u64;
                let looked = |x: u64| if own.is_empty() { x ^ 6 } else { x.wrapping_mul(31).wrapping_add(own[(x % own.len() as u64) as usize]) ^ 6 };
                let mixed = |x: u64| x.wrapping_add(by).rotate_left(7) ^ by ^ 5 ^ 1;
                let mut all: Vec<u64> = own.iter().map(|x| looked(mixed(*x))).collect();
                all.push((0..own.len() & 7).fold(by, |x, _| x.wrapping_mul(3).wrapping_add(by)));
                all.extend(own.iter().map(|x| x.wrapping_add(by.to_string().len() as u64) ^ by >> 3));
                all.push((own.len() as u64) << 32 | own.len() as u64);
                Ok(list(all.into_iter().map(i128::from).collect::<Vec<i128>>()))
            }),
        },
        Helper {
            name: "all_accepted".into(),
            text: "struct TooLow { by: i64 }
struct Uneven { digits: String }
enum Unwanted {
    Low(i64)
    Odd { digits: String, len: usize }
}

impl From<TooLow> for Unwanted {
    fn from(move e: TooLow) -> Unwanted { Low(e.by) }
}

impl From<Uneven> for Unwanted {
    fn from(move e: Uneven) -> Unwanted {
        let len = e.digits.len
        Odd { digits: move e.digits, len }
    }
}

fn not_low(x: i64) -> i64
    fails TooLow
{
    if x < -9 { fail TooLow { by: -9 -% x } }
    x >> 1
}

fn even(x: i64) -> i64
    needs Alloc
    fails Uneven
{
    if x % 2 != 0 { fail Uneven { digits: \"{x}\".to_string() } }
    x
}

fn accepted(x: i64) -> i64
    needs Alloc
    fails Unwanted
{
    even(not_low(x)?)? +% 1
}

fn all_accepted(xs: [i64]) -> i64
    needs Alloc
{
    var total = 0i64
    for x in xs {
        let r = try accepted(x)
        total = total +% match r {
            Ok(v) => v
            Err(Low(by)) => by
            Err(Odd { digits, len }) => (digits.len * 100 + len) as i64
        }
    }
    total
}".into(),
            params: || vec![(Mode::Read, Ty::Slice(Box::new(Ty::I64)))],
            ret: || Ty::I64,
            allocates: true,
            run: Box::new(|v| {
                let one = |x: i128| {
                    let x = x as i64;
                    let half = x >> 1;
                    match () {
                        _ if x < -9 => (-9i64).wrapping_sub(x),
                        _ if half % 2 != 0 => half.to_string().len() as i64 * 101,
                        _ => half.wrapping_add(1),
                    }
                };
                Ok(Value::Int(ints(&v[0]).into_iter().map(one).fold(0i64, i64::wrapping_add) as i128))
            }),
        },
        Helper {
            name: "small_floats".into(),
            text: "fn small_floats(xs: [u16]) -> u32 {
    var s = 0.0f32
    for x in xs { s = s * 0.5 + x as f32 / 3.0 }
    if s.is_nan() { 0 } else { s.to_bits() }
}".into(),
            params: || vec![(Mode::Read, Ty::Slice(Box::new(Ty::Int(IntTy::U16))))],
            ret: || Ty::U32,
            allocates: false,
            run: Box::new(|v| Ok(Value::Int(ints(&v[0]).into_iter().fold(0f32, |s, x| s * 0.5 + x as f32 / 3.0).to_bits() as i128))),
        },
        Helper {
            name: "told_to_a_list".into(),
            text: "service Teller {
    fn tell(x: u64)
    fn told() -> u64
}

impl Teller for Vec<u64> {
    fn tell(mut self, x: u64) { if self.len > 0 { self[x as usize % self.len] ^= x } }
    fn told(self) -> u64 { self.iter().fold(self.len as u64, |h, x| h *% 31 +% x) }
}

impl Teller for [u32; 4] {
    fn tell(mut self, x: u64) { self[(x & 3) as usize] +%= x as u32 }
    fn told(self) -> u64 { self[0] as u64 | (self[3] as u64) << 32 }
}

fn tell_all(xs: [u64]) -> u64
    needs Teller
{
    for x in xs { Teller.tell(x) }
    Teller.told()
}

fn told_to_a_list(xs: [u64], n: usize) -> Vec<u64>
    needs Alloc
{
    var all: Vec<u64> = []
    for i in 0..n & 31 { all.push(i as u64) }
    var told: Vec<Vec<u64>> = []
    {
        provide Teller = all.clone()
        told.push([tell_all(xs), 1])
        Teller.tell(5)
        told.push([Teller.told()])
    }
    {
        provide Teller = [0u32; 4]
        told.push([tell_all(xs)])
    }
    told.push(move all)
    told.iter().flat_map(|t| t.iter()).collect()
}".into(),
            params: || vec![(Mode::Read, u64s()), (Mode::Read, Ty::USIZE)],
            ret: || Ty::U64.vec(),
            allocates: true,
            run: Box::new(|v| {
                let n = v[1].int() as u64 & 31;
                let mut all: Vec<u64> = (0..n).collect();
                let mut sums = [0u32; 4];
                let told = |all: &[u64]| all.iter().fold(n, |h, x| h.wrapping_mul(31).wrapping_add(*x));
                let tell = |all: &mut Vec<u64>, x: u64| {
                    if n > 0 {
                        all[(IntTy::Usize.wrap(x as i128) as u64 % n) as usize] ^= x;
                    }
                };
                for x in ints(&v[0]) {
                    let x = x as u64;
                    tell(&mut all, x);
                    sums[(x & 3) as usize] = sums[(x & 3) as usize].wrapping_add(x as u32);
                }
                let mut out = vec![told(&all), 1];
                tell(&mut all, 5);
                out.extend([told(&all), sums[0] as u64 | (sums[3] as u64) << 32]);
                out.extend(0..n);
                Ok(list(out.into_iter().map(i128::from).collect::<Vec<i128>>()))
            }),
        },
        Helper {
            name: "ring_marks".into(),
            text: "trait Folds {
    type Sum
    fn name() -> str
    fn started() -> Self.Sum
    fn folded(self, mut into: Self.Sum)
    fn twice(self, mut into: Self.Sum) {
        self.folded(mut into)
        self.folded(mut into)
    }
}

impl Folds for u64 {
    type Sum = u64
    fn name() -> str { \"wide\" }
    fn started() -> u64 { 7 }
    fn folded(self, mut into: u64) { into = into *% 31 +% self }
}

impl Folds for u8 {
    type Sum = (u64, [u8; 3])
    fn name() -> str { \"a\" }
    fn started() -> (u64, [u8; 3]) { (0, [1; 3]) }
    fn folded(self, mut into: (u64, [u8; 3])) {
        into.0 += 1
        into.1[(self % 3) as usize] +%= self
    }
    fn twice(self, mut into: (u64, [u8; 3])) { into.0 = into.0 << 1 }
}

struct Ring<T, const N: usize> { slots: [Option<T>; N], next: usize }

impl<T: Copy + Folds, const N: usize> Ring<T, N> {
    fn new() -> Ring<T, N> { Ring { slots: [None; N], next: 0 } }
    fn put(mut self, x: T) -> Option<T> {
        let was = self.slots[self.next % N]
        self.slots[self.next % N] = Some(x)
        self.next += 1
        was
    }
    fn kept(self) -> T.Sum {
        var sum = T.started()
        for i in 0..N {
            match self.slots[(self.next + i) % N] {
                Some(x) if i % 2 == 0 => x.folded(mut sum)
                Some(x) => x.twice(mut sum)
                None => {}
            }
        }
        sum
    }
}

fn wide<T: Folds, const N: usize>(xs: [T; N]) -> usize { T.name().len * N + xs.len }

fn ring_marks(xs: [u64]) -> [u64; 4] {
    var first: Ring<u64, 3> = Ring.new()
    var last: Ring<u8, 5> = Ring.new()
    for x in xs { if first.put(x) is Some(y) { last.put(y as u8) } }
    let (n, parts) = last.kept()
    [first.kept(), n, parts[0] as u64 | parts[1] as u64 << 20 | parts[2] as u64 << 40, (wide([1u8; 5]) * 100 + wide([1u64, 2, 3])) as u64]
}".into(),
            params: || vec![(Mode::Read, u64s())],
            ret: || Ty::Array(Box::new(Ty::U64), 4),
            allocates: false,
            run: Box::new(|v| {
                let mut first = [None; 3];
                let mut last = [None; 5];
                let (mut a, mut b) = (0, 0);
                for x in ints(&v[0]) {
                    if let Some(y) = first[a % 3].replace(x as u64) {
                        last[b % 5] = Some(y as u8);
                        b += 1;
                    }
                    a += 1;
                }
                let mut sum = 7u64;
                for i in 0..3 {
                    for x in first[(a + i) % 3].iter().flat_map(|x| std::iter::repeat_n(*x, 1 + i % 2)) {
                        sum = sum.wrapping_mul(31).wrapping_add(x);
                    }
                }
                let (mut n, mut parts) = (0u64, [1u8; 3]);
                for i in 0..5 {
                    match last[(b + i) % 5] {
                        Some(x) if i % 2 == 0 => {
                            n += 1;
                            parts[x as usize % 3] = parts[x as usize % 3].wrapping_add(x);
                        }
                        Some(_) => n <<= 1,
                        None => {}
                    }
                }
                let parts = parts.map(u64::from);
                Ok(list([sum, n, parts[0] | parts[1] << 20 | parts[2] << 40, 1015].map(i128::from)))
            }),
        },
        Helper {
            name: "queues".into(),
            text: "use std.collections.{Deque, MinHeap, Reverse}
use std.btree.{BTree, SortedSet}

fn queues(xs: [u32]) -> Vec<u64>
    needs Alloc
{
    var line: Deque<(u32, String)> = Deque.new()
    var seen: Set<u32> = Set.new()
    var low: MinHeap<(Reverse<u8>, u32)> = MinHeap.new()
    var by: BTree<u32, Vec<u32>> = BTree.new()
    var tall: SortedSet<i16> = SortedSet.new()
    var all: Vec<u64> = []
    for x in xs {
        match x % 5 {
            0 => if line.pop_front() is Some((n, text)) { all.push(n as u64 << 8 | text.len as u64) }
            1 => if line.pop_back() is Some((_, text)) { all.push(text.len as u64) }
            2 => line.push_front((x, \"{x}\".to_string()))
            _ => line.push_back((x ^ 1, \"text {x} of some length\".to_string()))
        }
        if !seen.insert(x % 7) {
            seen.remove((x >> 3) % 7)
            all.push(seen.len as u64)
        }
        low.push((Reverse { value: (x % 3) as u8 }, x))
        by.update(x % 11, [], |mut known| known.push(x))
        tall.insert((x % 64) as i16 - 32)
    }
    all.push(line.iter().fold(line.len as u64, |h, (n, text)| h *% 31 +% n as u64 +% text.len as u64))
    if by.first() is Some((k, _)) {
        let k = k
        if by.remove(k) is Some(gone) { all.push(gone.len as u64 << 32 | k as u64) }
    }
    for (k, known) in by.range(2, 9) { all.push(known.iter().fold(k as u64, |h, x| h *% 31 +% x as u64)) }
    while low.pop() is Some((Reverse { value: turn }, x)) { all.push(turn as u64 << 40 | x as u64) }
    all.push(tall.rev().fold(tall.len as u64, |h, x| h *% 31 +% x as u64))
    all
}".into(),
            params: || vec![(Mode::Read, Ty::Slice(Box::new(Ty::U32)))],
            ret: || Ty::U64.vec(),
            allocates: true,
            run: Box::new(|v| {
                let mut line: std::collections::VecDeque<(u32, usize)> = Default::default();
                let mut seen = std::collections::BTreeSet::new();
                let mut low = vec![];
                let mut by: std::collections::BTreeMap<u32, Vec<u32>> = Default::default();
                let mut tall = std::collections::BTreeSet::new();
                let mut all: Vec<u64> = vec![];
                for x in ints(&v[0]) {
                    let x = x as u32;
                    let digits = x.to_string().len();
                    match x % 5 {
                        0 => all.extend(line.pop_front().map(|(n, len)| (n as u64) << 8 | len as u64)),
                        1 => all.extend(line.pop_back().map(|(_, len)| len as u64)),
                        2 => line.push_front((x, digits)),
                        _ => line.push_back((x ^ 1, digits + 20)),
                    }
                    if !seen.insert(x % 7) {
                        seen.remove(&((x >> 3) % 7));
                        all.push(seen.len() as u64);
                    }
                    low.push((std::cmp::Reverse(x % 3), x));
                    by.entry(x % 11).or_default().push(x);
                    tall.insert((x % 64) as i64 - 32);
                }
                let mixed = |start: u64, items: &mut dyn Iterator<Item = u64>| items.fold(start, |h, x| h.wrapping_mul(31).wrapping_add(x));
                all.push(line.iter().fold(line.len() as u64, |h, (n, len)| h.wrapping_mul(31).wrapping_add(*n as u64).wrapping_add(*len as u64)));
                all.extend(by.pop_first().map(|(k, gone)| (gone.len() as u64) << 32 | k as u64));
                all.extend(by.range(2..9).map(|(k, known)| mixed(*k as u64, &mut known.iter().map(|x| *x as u64))));
                low.sort();
                all.extend(low.iter().map(|(turn, x)| (turn.0 as u64) << 40 | *x as u64));
                all.push(mixed(tall.len() as u64, &mut tall.iter().rev().map(|x| *x as u64)));
                Ok(list(all.into_iter().map(i128::from).collect::<Vec<i128>>()))
            }),
        },
        Helper {
            name: "looked_through".into(),
            text: "fn largest(xs: [i32]) -> Option<i32>
    ensures match result {
        Some(m) => (forall x in xs: x <= m) && (exists x in xs: x == m)
        None => xs.len == 0
    }
{
    if xs.len == 0 { return None }
    var at = 0usize
    for i in 1..xs.len
        invariant at < xs.len
        invariant forall j in 0..i: xs[j] <= xs[at]
    {
        if xs[i] > xs[at] { at = i }
    }
    assert xs[at] == xs[at]
    Some(xs[at])
}

fn in_order(xs: [i32]) -> bool
    ensures result implies forall i, j in 0..xs.len: i <= j implies xs[i] <= xs[j]
{
    if xs.len == 0 { return true }
    for i in 1..xs.len
        invariant forall a, b in 0..i: a <= b implies xs[a] <= xs[b]
    {
        if xs[i - 1] > xs[i] { return false }
    }
    true
}

fn first_low(xs: [i32], under: i32) -> usize
    ensures result <= xs.len
    ensures forall x in xs[..result]: x >= under
    ensures result < xs.len implies xs[result] < under
{
    var i = 0usize
    while i < xs.len && xs[i] >= under
        invariant i <= xs.len
        invariant forall x in xs[..i]: x >= under
        decreases xs.len - i
    {
        i += 1
    }
    i
}

fn looked_through(xs: [i32], under: i32) -> (Option<i32>, bool, usize, i32) {
    let i = first_low(xs, under)
    let low = if i < xs.len { xs[i] } else { under }
    (largest(xs), in_order(xs), i, low)
}".into(),
            params: || vec![(Mode::Read, Ty::Slice(Box::new(Ty::Int(IntTy::I32)))), (Mode::Read, Ty::Int(IntTy::I32))],
            ret: || Ty::Tuple(vec![Ty::Int(IntTy::I32).option(), Ty::Bool, Ty::USIZE, Ty::Int(IntTy::I32)]),
            allocates: false,
            run: Box::new(|v| {
                let xs = ints(&v[0]);
                let under = v[1].int();
                let i = xs.iter().position(|x| *x < under).unwrap_or(xs.len());
                let largest = xs.iter().max().map_or(Value::none(), |x| Value::some(Value::Int(*x)));
                Ok(Value::Tuple(vec![largest, Value::Bool(xs.is_sorted()), count(i), Value::Int(xs.get(i).copied().unwrap_or(under))]))
            }),
        },
    ]
}
