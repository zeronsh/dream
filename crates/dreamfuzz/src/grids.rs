use crate::dice::Dice;
use crate::helpers::Helper;
use crate::model::tree::{Mode, Ty};
use crate::model::value::Value;

pub const SPREAD: u64 = 0x9e37_79b9_7f4a_7c15;
const WIDEST: u64 = 31;

pub struct Item {
    pub ty: &'static str,
    pub make: &'static str,
    pub digest: &'static str,
    pub signs: [&'static str; 3],
    pub made: fn(u64) -> u64,
    pub small: fn(u64) -> u64,
    pub add: fn(u64, u64) -> u64,
    pub sub: fn(u64, u64) -> u64,
    pub mul: fn(u64, u64) -> u64,
    pub digested: fn(u64) -> u64,
    pub is_nan: fn(u64) -> bool,
    pub per: fn(u64, u64) -> u64,
    pub is_less: fn(u64, u64) -> bool,
}
impl Item {
    pub fn told(&self, x: u64) -> u64 {
        if (self.is_nan)(x) { 0 } else { (self.digested)(x) }
    }
}

macro_rules! whole {
    ($name:literal, $u:ty, $i:ty) => {
        Item {
            ty: $name,
            make: concat!("x as ", $name),
            digest: "x as u64",
            signs: ["+%", "-%", "*%"],
            made: |x| x as $u as u64,
            small: |x| x,
            sub: |a, b| (a as $u).wrapping_sub(b as $u) as u64,
            is_nan: |_| false,
            per: |a, n| (a as $u as $i / n as $i) as $u as u64,
            is_less: |a, b| (a as $u as $i) < b as $u as $i,
            add: |a, b| (a as $u).wrapping_add(b as $u) as u64,
            mul: |a, b| (a as $u).wrapping_mul(b as $u) as u64,
            digested: |x| x as $u as $i as u64,
        }
    };
}
macro_rules! floating {
    ($name:literal, $f:ty, $u:ty) => {
        Item {
            ty: $name,
            make: concat!("((x & 0x3ff) as i64 - 512) as ", $name, " * 0.25"),
            digest: concat!("(x + 0.0).to_bits() as u64"),
            signs: ["+", "-", "*"],
            made: |x| (((x & 0x3ff) as i64 - 512) as $f * 0.25).to_bits() as u64,
            small: |x| (x as $f).to_bits() as u64,
            sub: |a, b| (<$f>::from_bits(a as $u) - <$f>::from_bits(b as $u)).to_bits() as u64,
            is_nan: |x| <$f>::from_bits(x as $u).is_nan(),
            per: |a, n| (<$f>::from_bits(a as $u) / n as $f).to_bits() as u64,
            is_less: |a, b| <$f>::from_bits(a as $u) < <$f>::from_bits(b as $u),
            add: |a, b| (<$f>::from_bits(a as $u) + <$f>::from_bits(b as $u)).to_bits() as u64,
            mul: |a, b| (<$f>::from_bits(a as $u) * <$f>::from_bits(b as $u)).to_bits() as u64,
            digested: |x| (<$f>::from_bits(x as $u) + 0.0).to_bits() as u64,
        }
    };
}

pub static ITEMS: [Item; 8] = [whole!("u8", u8, u8), whole!("i16", u16, i16), whole!("u16", u16, u16), whole!("i32", u32, i32), whole!("u32", u32, u32), whole!("i64", u64, i64), floating!("f32", f32, u32), floating!("f64", f64, u64)];

struct Grid<'a> {
    of: &'static Item,
    xs: &'a [u64],
    out: Vec<u64>,
    w: usize,
    h: usize,
}
impl Grid<'_> {
    fn at(&self, i: usize, j: usize) -> u64 {
        self.xs[i * self.w + j]
    }
    fn sum(&self, a: u64, b: u64) -> u64 {
        (self.of.add)(a, b)
    }
    fn product(&self, a: u64, b: u64) -> u64 {
        (self.of.mul)(a, b)
    }
}

struct Shape {
    name: &'static str,
    body: &'static str,
    run: fn(&mut Grid),
}

static SHAPES: [Shape; 13] = [
    Shape { name: "turned", body: "for i in ZERO..h { for j in ZERO..w { out[AT(j, h, i)] = xs[AT(i, w, j)] } }", run: |g| (0..g.h * g.w).for_each(|k| g.out[k % g.w * g.h + k / g.w] = g.xs[k]) },
    Shape { name: "turned_by_columns", body: "for j in ZERO..w { for i in ZERO..h { out[AT(j, h, i)] = xs[AT(i, w, j)] ADD xs[AT(i, w, j)] } }", run: |g| (0..g.h * g.w).for_each(|k| g.out[k % g.w * g.h + k / g.w] = g.sum(g.xs[k], g.xs[k])) },
    Shape {
        name: "blurred",
        body: "if h > 2 && w > 2 {\n        for i in ONE..h - 1 {\n            for j in ONE..w - 1 { out[AT(i, w, j)] = xs[AT(i - 1, w, j)] ADD xs[AT(i + 1, w, j)] ADD xs[AT(i, w, j - 1)] ADD xs[AT(i, w, j + 1)] }\n        }\n    }",
        run: |g| {
            for i in 1..g.h.saturating_sub(1) {
                for j in 1..g.w.saturating_sub(1) {
                    g.out[i * g.w + j] = g.sum(g.sum(g.sum(g.at(i - 1, j), g.at(i + 1, j)), g.at(i, j - 1)), g.at(i, j + 1));
                }
            }
        },
    },
    Shape { name: "columns", body: "for i in ZERO..h { for j in ZERO..w { out[j INDEX] = out[j INDEX] ADD xs[AT(i, w, j)] } }", run: columns },
    Shape { name: "columns_down", body: "for j in ZERO..w {\n        var s = 0 as TYPE\n        for i in ZERO..h { s = s ADD xs[AT(i, w, j)] }\n        out[j INDEX] = s\n    }", run: columns },
    Shape {
        name: "rows",
        body: "for i in ZERO..h {\n        var s = 0 as TYPE\n        for j in ZERO..w { s = s ADD xs[AT(i, w, j)] MUL xs[AT(i, w, j)] }\n        out[i INDEX] = s\n    }",
        run: |g| {
            for i in 0..g.h {
                g.out[i] = (0..g.w).fold(0, |s, j| g.sum(s, g.product(g.at(i, j), g.at(i, j))));
            }
        },
    },
    Shape {
        name: "carried",
        body: "for i in ONE..h { for j in ONE..w { out[AT(i, w, j)] = xs[AT(i, w, j)] ADD out[AT(i - 1, w, j)] ADD out[AT(i, w, j - 1)] } }",
        run: |g| {
            for i in 1..g.h {
                for j in 1..g.w {
                    g.out[i * g.w + j] = g.sum(g.sum(g.at(i, j), g.out[(i - 1) * g.w + j]), g.out[i * g.w + j - 1]);
                }
            }
        },
    },
    Shape {
        name: "products",
        body: "for i in ZERO..h {\n        for j in ZERO..h {\n            var s = 0 as TYPE\n            for k in ZERO..w { s = s ADD xs[AT(i, w, k)] MUL xs[AT(j, w, k)] }\n            out[AT(i, h, j)] = s\n        }\n    }",
        run: products,
    },
    Shape {
        name: "products_by_rows",
        body: "for i in ZERO..h {\n        for k in ZERO..w {\n            let x = xs[AT(i, w, k)]\n            for j in ZERO..h { out[AT(i, h, j)] = out[AT(i, h, j)] ADD x MUL xs[AT(j, w, k)] }\n        }\n    }",
        run: products,
    },
    Shape {
        name: "corner",
        body: "for i in ZERO..h / 2 { for j in ZERO..w / 2 { out[AT(i, w, j)] = xs[AT(i + h / 2, w, j + w / 2)] } }",
        run: |g| {
            for i in 0..g.h / 2 {
                for j in 0..g.w / 2 {
                    g.out[i * g.w + j] = g.at(i + g.h / 2, j + g.w / 2);
                }
            }
        },
    },
    Shape {
        name: "mirrored",
        body: "for i in ZERO..h { for j in ZERO..w { out[AT(i, w, w - 1 - j)] = xs[AT(i, w, j)] ADD xs[j INDEX] } }",
        run: |g| {
            for i in 0..g.h {
                for j in 0..g.w {
                    g.out[i * g.w + g.w - 1 - j] = g.sum(g.at(i, j), g.at(0, j));
                }
            }
        },
    },
    Shape {
        name: "moved_down",
        body: "for i in ZERO..h { for j in ZERO..w { out[AT(i, w, j)] = xs[AT(i, w, j)] } }\n    for i in ONE..h { for j in ZERO..w { out[AT(i, w, j)] = out[AT(i - 1, w, j)] MUL xs[AT(i, w, j)] } }",
        run: |g| {
            let n = g.w * g.h;
            g.out[..n].copy_from_slice(&g.xs[..n]);
            for k in g.w..n {
                g.out[k] = g.product(g.out[k - g.w], g.xs[k]);
            }
        },
    },
    Shape {
        name: "half_filled",
        body: "for i in ZERO..h { for j in ZERO..i + 1 { if j < w { out[AT(i, h, j)] = xs[AT(i, w, j)] ADD xs[AT(i, w, 0)] } } }",
        run: |g| {
            for i in 0..g.h {
                for j in 0..g.w.min(i + 1) {
                    g.out[i * g.h + j] = g.sum(g.at(i, j), g.at(i, 0));
                }
            }
        },
    },
];

fn columns(g: &mut Grid) {
    for j in 0..g.w {
        g.out[j] = (0..g.h).fold(0, |s, i| g.sum(s, g.at(i, j)));
    }
}
fn products(g: &mut Grid) {
    for i in 0..g.h {
        for j in 0..g.h {
            g.out[i * g.h + j] = (0..g.w).fold(0, |s, k| g.sum(s, g.product(g.at(i, k), g.at(j, k))));
        }
    }
}

fn places(body: &str, index: &str, times: &str, plus: &str) -> String {
    let mut out = String::new();
    let mut rest = body;
    while let Some(k) = rest.find("AT(") {
        out.push_str(&rest[..k]);
        let end = k + rest[k..].find(')').expect("every place is closed");
        let [row, width, column] = rest[k + 3..end].split(", ").collect::<Vec<_>>()[..] else { unreachable!() };
        let row = if row.contains(' ') { format!("({row})") } else { row.to_owned() };
        let place = format!("{row} {times} {width} {plus} {column}");
        out.push_str(&if index.is_empty() { place } else { format!("({place}) as usize") });
        rest = &rest[end + 1..];
    }
    out + rest
}

pub fn helper(seed: u64) -> Helper {
    let mut d = Dice::new(seed ^ 0x6219_d5e1);
    let (item, shape) = (&ITEMS[d.below(ITEMS.len())], &SHAPES[d.below(SHAPES.len())]);
    let number = d.pick(&["usize", "usize", "usize", "u32", "i32", "i64", "u64"]);
    let square = d.chance(40);
    let apart = if d.chance(70) { "@noinline\n" } else { "" };
    let index = if number == "usize" { "" } else { " as usize" };
    let subtracts = shape.body.contains("- 1");
    let (times, plus) = if subtracts || d.chance(70) { ("*", "+") } else { ("*%", "+%") };
    let name = format!("grid_{}_{seed}", shape.name);
    let body = places(shape.body, index, times, plus).replace(" INDEX", index).replace("ZERO", &format!("0{number}")).replace("ONE", &format!("1{number}")).replace("TYPE", item.ty).replace("ADD", item.signs[0]).replace("MUL", item.signs[2]);
    let (ty, make, digest) = (item.ty, item.make, item.digest);
    let nan = if ty.starts_with('f') { format!("if x.is_nan() {{ 0 }} else {{ {digest} }}") } else { digest.to_owned() };
    let taller = if square { 0 } else { d.below(4) as u64 };
    let body = if square { body.replace("h {", "w {").replace("h - 1", "w - 1").replace("h / 2", "w / 2").replace("h > 2", "w > 2").replace(" h ", " w ") } else { body };
    let (contract, guard) = if number == "usize" && d.chance(50) {
        let of = if square { "w" } else { "h" };
        let known = |xs: &str| format!("w <= {WIDEST} && {of} <= {WIDEST} && {xs}.len == {of} * w && out.len >= w * {of} && out.len >= {of} * {of} && out.len >= w * w");
        (format!("\n    requires {}\n", known("xs")), format!("if {} ", known("all")))
    } else {
        (" ".to_owned(), String::new())
    };
    let (height, given_height) = if square { (String::new(), String::new()) } else { (format!(", h: {number}"), format!(", h as {number}")) };
    let text = format!(
        "fn make_{name}(x: u64) -> {ty} {{ {make} }}\n\nfn digest_{name}(x: {ty}) -> u64 {{ {nan} }}\n\n\
         {apart}fn on_{name}(xs: [{ty}], mut out: [{ty}], w: {number}{height}){contract}{{\n    {body}\n}}\n\n\
         fn {name}(xs: [u64], n: u64, start: u64) -> u64\n    needs Alloc\n{{\n    \
         let (w, h) = ((n & {WIDEST}) as usize, (n >> {taller} & {WIDEST}) as usize)\n    let most = max(w, h)\n    \
         let all: Vec<{ty}> = (0..w * h).iter().map(|i| make_{name}(if i < xs.len {{ xs[i] }} else {{ (start +% i as u64) *% 0x9e3779b97f4a7c15 >> 7 }})).collect()\n    \
         var out: Vec<{ty}> = [0 as {ty}; most * most]\n    {guard}{{ on_{name}(all, mut out, w as {number}{given_height}) }}\n    \
         out.iter().fold(0u64, |s, x| s *% 31 +% digest_{name}(x))\n}}"
    );
    Helper {
        text,
        name,
        params: || vec![(Mode::Read, Ty::Slice(Box::new(Ty::U64))), (Mode::Read, Ty::U64), (Mode::Read, Ty::U64)],
        ret: || Ty::U64,
        allocates: true,
        run: Box::new(move |v| {
            let given: Vec<u64> = v[0].items().iter().map(|x| x.int() as u64).collect();
            let (n, start) = (v[1].int() as u64, v[2].int() as u64);
            let (w, h) = ((n & WIDEST) as usize, (n >> taller & WIDEST) as usize);
            let xs: Vec<u64> = (0..w * h).map(|i| (item.made)(given.get(i).copied().unwrap_or(start.wrapping_add(i as u64).wrapping_mul(SPREAD) >> 7))).collect();
            let mut g = Grid { of: item, xs: &xs, out: vec![0; w.max(h) * w.max(h)], w, h };
            if w > 0 && h > 0 {
                (shape.run)(&mut g);
            }
            let digest = g.out.iter().fold(0u64, |s, x| s.wrapping_mul(31).wrapping_add(item.told(*x)));
            Ok(Value::Int(digest as i128))
        }),
    }
}
