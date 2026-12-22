use crate::helpers::Helper;
use crate::model::tree::{Mode, Ty};
use crate::model::value::Value;
use dream_ir::TrapCode;

type State = [u64; 3];

struct Operation {
    name: &'static str,
    ty: &'static str,
    items: &'static str,
    body: &'static str,
    laws: &'static [&'static str],
    make: &'static str,
    digest: &'static str,
    combine: fn(State, State) -> Option<State>,
    made: fn(u64) -> State,
    digested: fn(State) -> u64,
}

struct Shape {
    name: &'static str,
    body: &'static str,
    run: fn(&mut Turns, &[u64], u64, u64) -> Option<State>,
}

struct Turns(&'static Operation);
impl Turns {
    fn with(&self, a: State, b: State) -> Option<State> {
        (self.0.combine)(a, b)
    }
    fn made(&self, x: u64) -> State {
        (self.0.made)(x)
    }
}

const ASSOCIATES: &str = "OP(OP(a, b), c) == OP(a, OP(b, c))";
const COMMUTES: &str = "OP(a, b) == OP(b, a)";
const REPEATS: &str = "OP(a, a) == a";
const ZERO: &str = "OP(0, a) == a";

const SPREAD: u64 = 0x9e37_79b9_7f4a_7c15;

fn one(x: u64) -> State {
    [x, 0, 0]
}
fn first(s: State) -> u64 {
    s[0]
}
fn mixed(s: State) -> u64 {
    s[0].wrapping_mul(31).wrapping_add(s[1]).wrapping_mul(31).wrapping_add(s[2])
}

static OPERATIONS: &[Operation] = &[
    Operation { name: "capped", ty: "u64", items: "", body: "a +| b", laws: &[ASSOCIATES, COMMUTES, ZERO], make: "x", digest: "s", combine: |a, b| Some(one(a[0].saturating_add(b[0]))), made: one, digested: first },
    Operation { name: "capped_small", ty: "u8", items: "", body: "a +| b", laws: &[ZERO, COMMUTES, ASSOCIATES], make: "(x & 7) as u8", digest: "s as u64", combine: |a, b| Some(one((a[0] + b[0]).min(255))), made: |x| one(x & 7), digested: first },
    Operation { name: "wrapped", ty: "u32", items: "", body: "a +% b", laws: &[ASSOCIATES, COMMUTES, ZERO], make: "x as u32", digest: "s as u64", combine: |a, b| Some(one((a[0] + b[0]) as u32 as u64)), made: |x| one(x as u32 as u64), digested: first },
    Operation {
        name: "larger",
        ty: "i64",
        items: "",
        body: "if a < b { b } else { a }",
        laws: &[ASSOCIATES, COMMUTES, REPEATS],
        make: "x as i64",
        digest: "s as u64",
        combine: |a, b| Some(one((a[0] as i64).max(b[0] as i64) as u64)),
        made: one,
        digested: first,
    },
    Operation { name: "crossed", ty: "u16", items: "", body: "a ^ b", laws: &[ASSOCIATES, COMMUTES, ZERO], make: "(x >> 7) as u16", digest: "s as u64", combine: |a, b| Some(one(a[0] ^ b[0])), made: |x| one((x >> 7) as u16 as u64), digested: first },
    Operation { name: "earlier", ty: "u32", items: "", body: "a", laws: &[ASSOCIATES, REPEATS], make: "x as u32", digest: "s as u64", combine: |a, _| Some(a), made: |x| one(x as u32 as u64), digested: first },
    Operation { name: "latest", ty: "u32", items: "", body: "b", laws: &[ASSOCIATES, REPEATS], make: "x as u32", digest: "s as u64", combine: |_, b| Some(b), made: |x| one(x as u32 as u64), digested: first },
    Operation {
        name: "found",
        ty: "FoundState",
        items: "@derive(Eq, Debug)\nstruct FoundState { any: bool, at: u32 }\n\n",
        body: "if a.any { a } else { b }",
        laws: &[ASSOCIATES, REPEATS],
        make: "FoundState { any: x % 5 == 1, at: x as u32 }",
        digest: "(s.any as u64 *% 31 +% s.at as u64) *% 31",
        combine: |a, b| Some(if a[0] != 0 { a } else { b }),
        made: |x| [(x % 5 == 1) as u64, x as u32 as u64, 0],
        digested: mixed,
    },
    Operation {
        name: "affine",
        ty: "AffineState",
        items: "@derive(Eq, Debug)\nstruct AffineState { m: u64, k: u64 }\n\n",
        body: "AffineState { m: a.m *% b.m, k: a.k *% b.m +% b.k }",
        laws: &[ASSOCIATES, "OP(AffineState { m: 1, k: 0 }, a) == a", "OP(a, AffineState { m: 1, k: 0 }) == a"],
        make: "AffineState { m: x | 1, k: x >> 3 }",
        digest: "(s.m *% 31 +% s.k) *% 31",
        combine: |a, b| Some([a[0].wrapping_mul(b[0]), a[1].wrapping_mul(b[0]).wrapping_add(b[1]), 0]),
        made: |x| [x | 1, x >> 3, 0],
        digested: mixed,
    },
    Operation {
        name: "affine_small",
        ty: "SmallAffineState",
        items: "@derive(Eq, Debug)\nstruct SmallAffineState { m: u8, k: u8 }\n\n",
        body: "SmallAffineState { m: a.m *% b.m, k: a.k *% b.m +% b.k }",
        laws: &["OP(a, SmallAffineState { m: 1, k: 0 }) == a", ASSOCIATES],
        make: "SmallAffineState { m: x as u8 | 1, k: (x >> 9) as u8 }",
        digest: "(s.m as u64 *% 31 +% s.k as u64) *% 31",
        combine: |a, b| Some([(a[0] * b[0]) as u8 as u64, (a[1] * b[0] + b[1]) as u8 as u64, 0]),
        made: |x| [x as u8 as u64 | 1, (x >> 9) as u8 as u64, 0],
        digested: mixed,
    },
    Operation {
        name: "hull",
        ty: "HullState",
        items: "@derive(Eq, Debug)\nstruct HullState { low: i32, high: i32 }\n\n",
        body: "HullState { low: if a.low < b.low { a.low } else { b.low }, high: if a.high < b.high { b.high } else { a.high } }",
        laws: &[ASSOCIATES, COMMUTES, REPEATS],
        make: "HullState { low: x as i32, high: (x >> 5) as i32 }",
        digest: "(s.low as u64 *% 31 +% s.high as u64) *% 31",
        combine: |a, b| Some([(a[0] as i64).min(b[0] as i64) as u64, (a[1] as i64).max(b[1] as i64) as u64, 0]),
        made: |x| [x as i32 as i64 as u64, (x >> 5) as i32 as i64 as u64, 0],
        digested: mixed,
    },
    Operation {
        name: "merged",
        ty: "MergedState",
        items: "@derive(Eq, Debug)\nstruct MergedState { sum: u32, count: u32, high: u32 }\n\n",
        body: "MergedState { sum: a.sum + b.sum, count: a.count +% b.count, high: if a.high < b.high { b.high } else { a.high } }",
        laws: &[ASSOCIATES, COMMUTES],
        make: "MergedState { sum: (x & 0xff_ffff) as u32, count: 1, high: (x >> 3) as u32 }",
        digest: "(s.sum as u64 *% 31 +% s.count as u64) *% 31 +% s.high as u64",
        combine: |a, b| u32::try_from(a[0] + b[0]).ok().map(|sum| [sum as u64, (a[1] + b[1]) as u32 as u64, a[2].max(b[2])]),
        made: |x| [x & 0xff_ffff, 1, (x >> 3) as u32 as u64],
        digested: mixed,
    },
];

static SHAPES: &[Shape] = &[
    Shape { name: "each", body: "    for x in ys { s = OP(s, make_OP(x)) }", run: |t, ys, _, start| ys.iter().try_fold(t.made(start), |s, y| t.with(s, t.made(*y))) },
    Shape { name: "some", body: "    for x in ys { if x % 3 != 0 { s = OP(s, make_OP(x)) } }", run: |t, ys, _, start| ys.iter().filter(|y| **y % 3 != 0).try_fold(t.made(start), |s, y| t.with(s, t.made(*y))) },
    Shape {
        name: "before",
        body: "    for x in ys { if x & 6 != 0 { s = OP(make_OP(x), OP(s, make_OP(2))) } }",
        run: |t, ys, _, start| {
            let mut s = t.made(start);
            for y in ys.iter().filter(|y| **y & 6 != 0) {
                s = t.with(s, t.made(2)).and_then(|s| t.with(t.made(*y), s))?;
            }
            Some(s)
        },
    },
    Shape { name: "fold", body: "    s = ys.iter().map(|x| make_OP(x ^ 5)).fold(s, |a, b| OP(a, b))", run: |t, ys, _, start| ys.iter().try_fold(t.made(start), |s, y| t.with(s, t.made(*y ^ 5))) },
    Shape {
        name: "power",
        body: "    let step = make_OP(start *% 77 +% 1)\n    for _ in 0..n & 0xfff { s = OP(s, step) }",
        run: |t, _, n, start| {
            let step = t.made(start.wrapping_mul(77).wrapping_add(1));
            (0..n & 0xfff).try_fold(t.made(start), |s, _| t.with(s, step))
        },
    },
    Shape { name: "twice", body: "    for i in 0..ys.len { s = OP(OP(s, make_OP(ys[i])), make_OP(i as u64)) }", run: |t, ys, _, start| ys.iter().enumerate().try_fold(t.made(start), |s, (i, y)| t.with(t.with(s, t.made(*y))?, t.made(i as u64))) },
    Shape { name: "until", body: "    for x in ys {\n        if x & 0xff == 9 { break }\n        s = OP(s, make_OP(x))\n    }", run: |t, ys, _, start| ys.iter().take_while(|y| **y & 0xff != 9).try_fold(t.made(start), |s, y| t.with(s, t.made(*y))) },
    Shape { name: "back", body: "    var i = ys.len\n    while i > 0 {\n        i -= 1\n        s = OP(make_OP(ys[i]), s)\n    }", run: |t, ys, _, start| ys.iter().rev().try_fold(t.made(start), |s, y| t.with(t.made(*y), s)) },
    Shape {
        name: "nested",
        body: "    for i in 0..n & 7 {\n        var inner = make_OP(i)\n        for x in ys { inner = OP(inner, make_OP(x +% i)) }\n        s = OP(s, inner)\n    }",
        run: |t, ys, n, start| {
            (0..n & 7).try_fold(t.made(start), |s, i| {
                let inner = ys.iter().try_fold(t.made(i), |s, y| t.with(s, t.made(y.wrapping_add(i))))?;
                t.with(s, inner)
            })
        },
    },
    Shape {
        name: "beside",
        body: "    var other = make_OP(n)\n    for x in ys {\n        s = OP(s, make_OP(x))\n        other = OP(make_OP(x >> 1), other)\n    }\n    s = OP(s, other)",
        run: |t, ys, n, start| {
            let (mut s, mut other) = (t.made(start), t.made(n));
            for y in ys {
                (s, other) = (t.with(s, t.made(*y))?, t.with(t.made(y >> 1), other)?);
            }
            t.with(s, other)
        },
    },
    Shape {
        name: "same",
        body: "    s = OP(s, s)\n    for x in ys { s = OP(OP(s, make_OP(x)), s) }",
        run: |t, ys, _, start| {
            let s = t.made(start);
            ys.iter().try_fold(t.with(s, s)?, |s, y| t.with(t.with(s, t.made(*y))?, s))
        },
    },
];

pub fn helpers() -> impl Iterator<Item = Helper> {
    OPERATIONS.iter().flat_map(|o| SHAPES.iter().map(move |s| helper(o, s)))
}

fn helper(o: &'static Operation, s: &'static Shape) -> Helper {
    let laws: String = o.laws.iter().map(|l| format!("    {l}\n")).collect();
    let (ty, name) = (o.ty, format!("{}_{}", o.name, s.name));
    let text = format!(
        "{}fn OP(a: {ty}, b: {ty}) -> {ty} {{ {} }}\n\nlaw OP_laws {{\n    any a: {ty}, b: {ty}, c: {ty}\n{laws}}}\n\nfn make_OP(x: u64) -> {ty} {{ {} }}\n\nfn digest_OP(s: {ty}) -> u64 {{ {} }}\n\n\
         fn {name}(xs: [u64], n: u64, start: u64) -> u64\n    needs Alloc\n{{\n    \
         let ys: Vec<u64> = (0..n & 0x1ff).iter().map(|i| if i < xs.len as u64 {{ xs[i as usize] }} else {{ (start +% i) *% 0x9e3779b97f4a7c15 >> (n & 63) }}).collect()\n    \
         var s = make_OP(start)\n{}\n    digest_OP(s)\n}}",
        o.items, o.body, o.make, o.digest, s.body
    );
    Helper {
        text: text.replace("OP", o.name),
        name,
        params: || vec![(Mode::Read, Ty::Slice(Box::new(Ty::U64))), (Mode::Read, Ty::U64), (Mode::Read, Ty::U64)],
        ret: || Ty::U64,
        allocates: true,
        run: Box::new(move |v| {
            let xs: Vec<u64> = v[0].items().iter().map(|x| x.int() as u64).collect();
            let (n, start) = (v[1].int() as u64, v[2].int() as u64);
            let ys: Vec<u64> = (0..n & 0x1ff).map(|i| xs.get(i as usize).copied().unwrap_or(start.wrapping_add(i).wrapping_mul(SPREAD) >> (n & 63))).collect();
            let s = (s.run)(&mut Turns(o), &ys, n, start).ok_or(TrapCode::Overflow)?;
            Ok(Value::Int((o.digested)(s) as i128))
        }),
    }
}
