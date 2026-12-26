use crate::dice::Dice;
use crate::helpers::Helper;
use crate::model::tree::{IntTy, Mode, Ty};
use crate::model::value::Value;
use dream_base::fused;

const SPREAD: u64 = 0x9e37_79b9_7f4a_7c15;
const ROOM: usize = 64;
const MOST_BYTES: usize = 32;
const TURNS: u64 = 3;

struct State<X> {
    v: [Vec<X>; 3],
    room: Vec<X>,
    h: u64,
}
type Step<X> = Box<dyn Fn(&mut State<X>, u64) + Send + Sync>;

struct Made<X> {
    text: String,
    steps: Vec<Step<X>>,
}

fn names(d: &mut Dice) -> (usize, usize, usize, usize) {
    (d.below(3), d.below(3), d.below(3), d.below(3))
}
const NAME: [&str; 3] = ["a", "b", "c"];

fn mixed(h: u64, x: u64) -> u64 {
    h.wrapping_mul(31).wrapping_add(x)
}

fn both<X: Copy + 'static>(to: usize, x: usize, y: usize, f: impl Fn(X, X) -> X + Send + Sync + 'static) -> Step<X> {
    Box::new(move |s, _| s.v[to] = s.v[x].iter().zip(&s.v[y]).map(|(p, q)| f(*p, *q)).collect())
}
fn each<X: Copy + 'static>(to: usize, x: usize, f: impl Fn(X) -> X + Send + Sync + 'static) -> Step<X> {
    Box::new(move |s, _| s.v[to] = s.v[x].iter().map(|p| f(*p)).collect())
}
fn whole<X: Copy + 'static>(to: usize, f: impl Fn(&State<X>) -> Vec<X> + Send + Sync + 'static) -> Step<X> {
    Box::new(move |s, _| s.v[to] = f(s))
}

fn moved<X: Copy + Send + Sync + 'static>(d: &mut Dice, n: usize, zero: X, ty: &str, kept: fn(X) -> bool) -> (String, Step<X>) {
    let (to, x, y, z) = names(d);
    let mask = if ty.starts_with('f') { format!("{}.lanes_lt(Simd<{ty}, {n}>.splat(0.0))", NAME[z]) } else { NAME[z].to_owned() };
    let (t, a, b, m) = (NAME[to], NAME[x], NAME[y], mask);
    let half = n / 2;
    let picked = move |s: &State<X>, at: usize| if at < n { s.v[x][at] } else { s.v[y][at - n] };
    let index = d.pick(&["u8", "u16", "u32"]);
    let index = if n * 4 > MOST_BYTES { "u8" } else { index };
    let list = |at: &[usize]| at.iter().map(|k| k.to_string()).collect::<Vec<_>>().join(", ");
    match d.below(if n >= 4 { 16 } else { 15 }) {
        0 => {
            let at: Vec<usize> = (0..n).map(|_| d.below(n + 1)).collect();
            (format!("{t} = {a}.permute(Simd<{index}, {n}>.load([{}]))", list(&at)), whole(to, move |s| at.iter().map(|k| s.v[x].get(*k).copied().unwrap_or(zero)).collect()))
        }
        1 => {
            let at: Vec<usize> = (0..n).map(|_| d.below(2 * n)).collect();
            (format!("{t} = {a}.pick({b}, Simd<{index}, {n}>.load([{}]))", list(&at)), whole(to, move |s| at.iter().map(|k| picked(s, *k)).collect()))
        }
        2 => (format!("{t} = {a}.reversed()"), whole(to, move |s| s.v[x].iter().rev().copied().collect())),
        3 => (format!("{t} = {a}.interleave_low({b})"), whole(to, move |s| (0..n).map(|k| picked(s, k / 2 + k % 2 * n)).collect())),
        4 => (format!("{t} = {a}.interleave_high({b})"), whole(to, move |s| (0..n).map(|k| picked(s, half + k / 2 + k % 2 * n)).collect())),
        5 => (format!("{t} = {a}.evens({b})"), whole(to, move |s| (0..n).map(|k| picked(s, 2 * k)).collect())),
        6 => (format!("{t} = {a}.odds({b})"), whole(to, move |s| (0..n).map(|k| picked(s, 2 * k + 1)).collect())),
        7 => {
            let by = d.below(n + 1);
            (format!("{t} = {a}.slide({b}, {by})"), whole(to, move |s| (0..n).map(|k| if k + by < 2 * n { picked(s, k + by) } else { zero }).collect()))
        }
        8 => (
            format!("{t} = {a}.compress({m})"),
            whole(to, move |s| {
                let mut all: Vec<X> = s.v[x].iter().zip(&s.v[z]).filter(|p| kept(*p.1)).map(|p| *p.0).collect();
                all.resize(n, zero);
                all
            }),
        ),
        9 => (
            format!("{t} = {a}.expand({m})"),
            whole(to, move |s| {
                let mut from = s.v[x].iter();
                s.v[z].iter().map(|k| if kept(*k) { *from.next().expect("enough of them") } else { zero }).collect()
            }),
        ),
        10 => {
            let at = d.below(ROOM - n + 1);
            (
                format!("let kept = {a}.compress_into({m}, mut room[{at}..])\n        h = h *% 31 +% kept as u64\n        room[{at} + kept..{at} + {n}].fill(0 as {ty})"),
                Box::new(move |s, _| {
                    let all: Vec<X> = s.v[x].iter().zip(&s.v[z]).filter(|p| kept(*p.1)).map(|p| *p.0).collect();
                    s.h = mixed(s.h, all.len() as u64);
                    s.room[at..at + n].fill(zero);
                    s.room[at..at + all.len()].copy_from_slice(&all);
                }),
            )
        }
        11 => {
            let at = d.below(ROOM - n + 1);
            (
                format!("{a}.store_where({m}, mut room[{at}..])"),
                Box::new(move |s, _| {
                    for k in 0..n {
                        if kept(s.v[z][k]) {
                            s.room[at + k] = s.v[x][k];
                        }
                    }
                }),
            )
        }
        12 => {
            let (at, count) = (d.below(ROOM - n + 1), d.below(n + 2).min(n));
            (
                format!("{a}.store_part(mut room[{at}..{at} + {count}])\n        {t} = Simd<{ty}, {n}>.load_part(room[{}..][..{count}], {b})", at / 2),
                Box::new(move |s, _| {
                    let first = s.v[x][..count].to_vec();
                    s.room[at..at + count].copy_from_slice(&first);
                    s.v[to] = (0..n).map(|k| if k < count { s.room[at / 2 + k] } else { s.v[y][k] }).collect();
                }),
            )
        }
        13 => {
            let at = d.below(ROOM - n);
            (format!("{t} = Simd<{ty}, {n}>.load_where({m}, room[{at} + (turn & 1) as usize..], {b})"), Box::new(move |s, turn| s.v[to] = (0..n).map(|k| if kept(s.v[z][k]) { s.room[at + (turn & 1) as usize + k] } else { s.v[y][k] }).collect()))
        }
        14 => {
            let at = d.below(n);
            (
                format!("{t} = {a}.with_lane({at}, {b}.lane(turn as usize % {n}))"),
                Box::new(move |s, turn| {
                    let mut all = s.v[x].clone();
                    all[at] = s.v[y][turn as usize % n];
                    s.v[to] = all;
                }),
            )
        }
        _ => {
            let (low, high) = (d.pick(&["low", "high"]), d.pick(&["low", "high"]));
            let from = move |part: &str| if part == "low" { 0 } else { half };
            (format!("{t} = {a}.{low}<{half}>().join<{n}>({b}.{high}<{half}>())"), whole(to, move |s| s.v[x][from(low)..from(low) + half].iter().chain(&s.v[y][from(high)..from(high) + half]).copied().collect()))
        }
    }
}

const NUMBERS: [IntTy; 8] = [IntTy::U8, IntTy::I8, IntTy::U16, IntTy::I16, IntTy::U32, IntTy::I32, IntTy::U64, IntTy::I64];

fn mask(yes: bool) -> i128 {
    if yes { -1 } else { 0 }
}

fn with_numbers(d: &mut Dice, t: IntTy, n: usize) -> (String, Step<i128>) {
    let (to, x, y, z) = names(d);
    let (r, a, b, m) = (NAME[to], NAME[x], NAME[y], NAME[z]);
    let bits = t.bits();
    let name = t.name();
    let ones = t.wrap(-1);
    let operator = |sign: &str| format!("{r} = {a} {sign} {b}");
    let method = |name: &str| format!("{r} = {a}.{name}({b})");
    let compared = |name: &str, f: fn(&i128, &i128) -> bool| (method(name), both(to, x, y, move |p: i128, q: i128| t.wrap(mask(f(&p, &q)))));
    match d.below(36) {
        0 => (operator("+"), both(to, x, y, move |p: i128, q: i128| t.wrap(p + q))),
        1 => (operator("-"), both(to, x, y, move |p: i128, q: i128| t.wrap(p - q))),
        2 | 3 => (operator("*"), both(to, x, y, move |p: i128, q| t.wrap(p.wrapping_mul(q)))),
        4 => (operator("&"), both(to, x, y, |p: i128, q: i128| p & q)),
        5 => (operator("|"), both(to, x, y, |p: i128, q: i128| p | q)),
        6 => (operator("^"), both(to, x, y, |p: i128, q: i128| p ^ q)),
        7 => (format!("{r} = -{a}"), each(to, x, move |p: i128| t.wrap(-p))),
        8 => (format!("{r} = {a} ^ Simd<{name}, {n}>.splat({ones})"), each(to, x, move |p: i128| t.wrap(!p))),
        9 => (method("and_not"), both(to, x, y, move |p: i128, q: i128| t.wrap(p & !q))),
        10 | 11 => {
            let by = d.below(bits as usize) as u32;
            (format!("{r} = {a} << {by}"), each(to, x, move |p: i128| t.wrap(p << by)))
        }
        12 | 13 => {
            let by = d.below(bits as usize) as u32;
            (format!("{r} = {a} >> {by}"), each(to, x, move |p: i128| p >> by))
        }
        14 => (method("min"), both(to, x, y, |p: i128, q: i128| p.min(q))),
        15 => (method("max"), both(to, x, y, |p: i128, q: i128| p.max(q))),
        16 => compared("lanes_eq", |p, q| p == q),
        17 => compared("lanes_ne", |p, q| p != q),
        18 => compared("lanes_lt", |p, q| p < q),
        19 => compared("lanes_gt", |p, q| p > q),
        20 => compared("lanes_le", |p, q| p <= q),
        21 => compared("lanes_ge", |p, q| p >= q),
        22 | 23 => (format!("{r} = {m}.select({a}, {b})"), whole(to, move |s| (0..n).map(|k| if highest(t, s.v[z][k]) { s.v[x][k] } else { s.v[y][k] }).collect())),
        24 => (method("add_saturating"), both(to, x, y, move |p: i128, q: i128| (p + q).clamp(t.min(), t.max()))),
        25 => (method("sub_saturating"), both(to, x, y, move |p: i128, q: i128| (p - q).clamp(t.min(), t.max()))),
        26 => (method("mul_high"), both(to, x, y, move |p: i128, q: i128| t.wrap(if t.signed() { (p * q) >> bits } else { ((p as u128 * q as u128) >> bits) as i128 }))),
        27 => (method("average"), both(to, x, y, move |p: i128, q: i128| (p + q + 1) >> 1)),
        28 => {
            let to_ty = other(d, n);
            (format!("{r} = {a}.to<{0}>().to<{1}>()", to_ty.name(), t.name()), each(to, x, move |p: i128| t.wrap(to_ty.wrap(p))))
        }
        29 => {
            let to_ty = other(d, n);
            (format!("{r} = {a}.narrow<{0}>().to<{1}>()", to_ty.name(), t.name()), each(to, x, move |p: i128| t.wrap(p.clamp(to_ty.min(), to_ty.max()))))
        }
        30 => {
            let size = n * bits as usize / 8;
            let fits: Vec<IntTy> = NUMBERS.into_iter().filter(|u| size / (u.bits() as usize / 8) >= 2 && size / (u.bits() as usize / 8) <= 32).collect();
            let u = d.pick(&fits);
            let lanes = size / (u.bits() as usize / 8);
            let seen = |v: &str| format!("{v}.view_as<{}, {lanes}>()", u.name());
            (
                format!("{r} = ({} + {}).view_as<{}, {n}>()", seen(a), seen(b), t.name()),
                whole(to, move |s| {
                    let sums: Vec<i128> = seen_as(u, &bytes_of(t, &s.v[x])).iter().zip(seen_as(u, &bytes_of(t, &s.v[y]))).map(|(p, q)| u.wrap(p + q)).collect();
                    seen_as(t, &bytes_of(u, &sums))
                }),
            )
        }
        31 => (format!("h = h *% 31 +% {a}.mask() as u64"), Box::new(move |s, _| s.h = mixed(s.h, s.v[x].iter().enumerate().map(|(k, p)| (highest(t, *p) as u64) << k).sum()))),
        32 => (format!("h = h *% 31 +% ({a}.any() as u64 *% 2 +% {b}.all() as u64)"), Box::new(move |s, _| s.h = mixed(s.h, s.v[x].iter().any(|p| highest(t, *p)) as u64 * 2 + s.v[y].iter().all(|p| highest(t, *p)) as u64))),
        33 => (format!("h = h *% 31 +% {a}.sum() as u64"), Box::new(move |s, _| s.h = mixed(s.h, t.wrap(s.v[x].iter().sum::<i128>()) as u64))),
        34 => (format!("h = (h *% 31 +% {a}.least() as u64) *% 31 +% {b}.greatest() as u64"), Box::new(move |s, _| s.h = mixed(mixed(s.h, *s.v[x].iter().min().unwrap() as u64), *s.v[y].iter().max().unwrap() as u64))),
        _ => {
            let by = d.between(1, 9) as i128;
            (format!("{r} = {a} + Simd<{0}, {n}>.steps() * Simd<{0}, {n}>.splat({by})", t.name()), whole(to, move |s| s.v[x].iter().enumerate().map(|(k, p)| t.wrap(p + t.wrap(k as i128 * by))).collect()))
        }
    }
}

fn highest(t: IntTy, x: i128) -> bool {
    x >> (t.bits() - 1) & 1 != 0
}
fn other(d: &mut Dice, n: usize) -> IntTy {
    let fits: Vec<IntTy> = NUMBERS.into_iter().filter(|u| u.bits() as usize / 8 * n <= MOST_BYTES).collect();
    d.pick(&fits)
}
fn bytes_of(t: IntTy, v: &[i128]) -> Vec<u8> {
    v.iter().flat_map(|x| x.to_le_bytes()[..t.bits() as usize / 8].to_vec()).collect()
}
fn seen_as(t: IntTy, bytes: &[u8]) -> Vec<i128> {
    bytes.chunks(t.bits() as usize / 8).map(|c| t.wrap(c.iter().rev().fold(0, |x, b| x << 8 | *b as i128))).collect()
}

fn rounded(single: bool, x: f64) -> f64 {
    if single { x as f32 as f64 } else { x }
}

fn with_floats(d: &mut Dice, single: bool, n: usize) -> (String, Step<f64>) {
    let (to, x, y, z) = names(d);
    let (r, a, b, m) = (NAME[to], NAME[x], NAME[y], NAME[z]);
    let operator = |sign: &str| format!("{r} = {a} {sign} {b}");
    let alone = |name: &str| format!("{r} = {a}.{name}()");
    let chosen = |name: &str, f: fn(f64, f64) -> bool| (format!("{r} = {a}.{name}({b}).select({m}, {a})"), whole(to, move |s: &State<f64>| (0..n).map(|k| if f(s.v[x][k], s.v[y][k]) { s.v[z][k] } else { s.v[x][k] }).collect()));
    match d.below(19) {
        0 | 1 => (operator("+"), both(to, x, y, move |p: f64, q: f64| rounded(single, p + q))),
        2 | 3 => (operator("-"), both(to, x, y, move |p: f64, q: f64| rounded(single, p - q))),
        4 | 5 => (operator("*"), both(to, x, y, move |p: f64, q: f64| rounded(single, p * q))),
        6 => (format!("{r} = {a} / ({b} * {b} + Simd<{}, {n}>.splat(1.0))", if single { "f32" } else { "f64" }), both(to, x, y, move |p: f64, q: f64| rounded(single, p / rounded(single, rounded(single, q * q) + 1.0)))),
        7 => (format!("{r} = -{a}"), each(to, x, |p: f64| -p)),
        8 => (alone("abs"), each(to, x, f64::abs)),
        9 => (alone("floor"), each(to, x, f64::floor)),
        10 => (alone("ceil"), each(to, x, f64::ceil)),
        11 => (alone("trunc"), each(to, x, f64::trunc)),
        12 => (format!("{r} = {a}.abs().sqrt()"), each(to, x, move |p: f64| rounded(single, p.abs().sqrt()))),
        13 => chosen("lanes_lt", |p, q| p < q),
        14 => chosen("lanes_ge", |p, q| p >= q),
        15 => chosen("lanes_eq", |p, q| p == q),
        16 => (format!("{r} = {a}.mul_add({b}, {m})"), whole(to, move |s: &State<f64>| (0..n).map(|k| if single { fused::single(s.v[x][k] as f32, s.v[y][k] as f32, s.v[z][k] as f32) as f64 } else { fused::double(s.v[x][k], s.v[y][k], s.v[z][k]) }).collect())),
        17 => (format!("h = h *% 31 +% {a}.lanes_lt({b}).mask() as u64"), Box::new(move |s, _| s.h = mixed(s.h, (0..n).map(|k| ((s.v[x][k] < s.v[y][k]) as u64) << k).sum()))),
        _ => (
            format!("{r} = {a}.lanes_gt({b}).select({a}, {b}).lanes_gt({m}).select({m}, {b})"),
            whole(to, move |s| {
                (0..n)
                    .map(|k| {
                        let high = if s.v[x][k] > s.v[y][k] { s.v[x][k] } else { s.v[y][k] };
                        if high > s.v[z][k] { s.v[z][k] } else { s.v[y][k] }
                    })
                    .collect()
            }),
        ),
    }
}

pub fn helper(seed: u64) -> Helper {
    let mut d = Dice::new(seed ^ 0x51d_1a4e5);
    let name = format!("vectors_{seed}");
    if d.chance(30) {
        let single = d.chance(60);
        let n = d.pick(if single { &[2, 4, 8] } else { &[2, 4] });
        let ty = if single { "f32" } else { "f64" };
        let made = steps(&mut d, |d| if d.chance(25) { moved(d, n, 0.0, ty, |x: f64| x < 0.0) } else { with_floats(d, single, n) });
        let read = format!("((x & 0x3ff) as i64 - 512) as {ty} * 0.25");
        let digest = if single { "((x + 0.0) as f64).to_bits()" } else { "(x + 0.0).to_bits()" };
        return finished(name, ty, n, &read, digest, made, |x| ((x & 0x3ff) as i64 - 512) as f64 * 0.25, |x| if x.is_nan() { 0 } else { (x + 0.0).to_bits() });
    }
    let t = d.pick(&NUMBERS);
    let fits: Vec<usize> = [2, 4, 8, 16, 32].into_iter().filter(|n| n * t.bits() as usize / 8 <= MOST_BYTES).collect();
    let n = d.pick(&fits);
    let kept: fn(i128) -> bool = match (t.signed(), t.bits()) {
        (true, _) => |x| x < 0,
        (_, 8) => |x| x > 0x7f,
        (_, 16) => |x| x > 0x7fff,
        (_, 32) => |x| x > 0x7fff_ffff,
        _ => |x| x > 0x7fff_ffff_ffff_ffff,
    };
    let made = steps(&mut d, |d| if d.chance(35) { moved(d, n, 0, t.name(), kept) } else { with_numbers(d, t, n) });
    finished(name, t.name(), n, &format!("x as {}", t.name()), "x as u64", made, move |x| t.wrap(x as i128), |x| x as u64)
}

fn steps<X>(d: &mut Dice, mut one: impl FnMut(&mut Dice) -> (String, Step<X>)) -> Made<X> {
    let mut made = Made { text: String::new(), steps: vec![] };
    for _ in 0..d.between(3, 12) {
        let (text, step) = one(d);
        made.text.push_str(&format!("        {text}\n"));
        made.steps.push(step);
    }
    made
}

#[allow(clippy::too_many_arguments)]
fn finished<X: Copy + 'static>(name: String, ty: &str, n: usize, read: &str, digest: &str, made: Made<X>, from: impl Fn(u64) -> X + Send + Sync + 'static, bits: impl Fn(X) -> u64 + Send + Sync + 'static) -> Helper {
    let nan = if ty.starts_with('f') { format!("if x.is_nan() {{ 0 }} else {{ {digest} }}") } else { digest.to_owned() };
    let digests: String = NAME.iter().map(|v| format!("    for x in {v}.to_array() {{ h = h *% 31 +% digest_{name}(x) }}\n")).collect();
    let text = format!(
        "fn read_{name}(x: u64) -> {ty} {{ {read} }}\n\nfn digest_{name}(x: {ty}) -> u64 {{ {nan} }}\n\nfn {name}(xs: [u64], n: u64, start: u64) -> u64 {{\n    \
         var room = [read_{name}(0); {ROOM}]\n    \
         for i in 0..{ROOM}usize {{ room[i] = read_{name}((if i < xs.len {{ xs[i] }} else {{ (start +% i as u64) *% 0x9e3779b97f4a7c15 }}) >> (n & 63)) }}\n    \
         var a = Simd<{ty}, {n}>.load(room)\n    var b = Simd<{ty}, {n}>.load(room[7..])\n    var c = Simd<{ty}, {n}>.load(room[13..])\n    var h = 0u64\n    \
         for turn in 0..{TURNS}u64 {{\n{}    }}\n{digests}    for x in room {{ h = h *% 31 +% digest_{name}(x) }}\n    h\n}}",
        made.text
    );
    Helper {
        text,
        name,
        params: || vec![(Mode::Read, Ty::Slice(Box::new(Ty::U64))), (Mode::Read, Ty::U64), (Mode::Read, Ty::U64)],
        ret: || Ty::U64,
        allocates: false,
        run: Box::new(move |v| {
            let xs: Vec<u64> = v[0].items().iter().map(|x| x.int() as u64).collect();
            let (by, start) = (v[1].int() as u64 & 63, v[2].int() as u64);
            let room: Vec<X> = (0..ROOM).map(|i| from(xs.get(i).copied().unwrap_or(start.wrapping_add(i as u64).wrapping_mul(SPREAD)) >> by)).collect();
            let mut s = State { v: [0, 7, 13].map(|at| room[at..at + n].to_vec()), room, h: 0 };
            for turn in 0..TURNS {
                made.steps.iter().for_each(|step| step(&mut s, turn));
            }
            let all = s.v.iter().flatten().chain(&s.room);
            Ok(Value::Int(all.fold(s.h, |h, x| mixed(h, bits(*x))) as i128))
        }),
    }
}
