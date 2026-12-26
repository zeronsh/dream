use dream_interp::fuzz::{Case, MEM_SIZE};
use dream_interp::rng::Rng;
use dream_ir::parse::parse_module;

const SLOT: i64 = 128;
const REACH: i64 = 512;
const GIVEN: i64 = 900;

#[derive(Clone)]
struct Number {
    name: String,
    bits: u32,
    all: Vec<i64>,
}

struct Text {
    r: Rng,
    lines: Vec<String>,
    next: u32,
    many: usize,
}

fn cut(x: i64, bits: u32) -> i64 {
    x << (64 - bits) >> (64 - bits)
}

fn unsigned(x: i64, bits: u32) -> i64 {
    if bits == 64 { x } else { x & ((1 << bits) - 1) }
}

impl Text {
    fn line(&mut self, text: String) -> String {
        self.next += 1;
        self.lines.push(format!("  v{} = {text}", self.next));
        format!("v{}", self.next)
    }
    fn constant(&mut self, bits: u32, x: i64) -> String {
        self.line(format!("iconst.i{bits} {}", cut(x, bits)))
    }
    fn cast(&mut self, x: &Number, to: u32) -> Number {
        if x.bits == to {
            return x.clone();
        }
        let how = if x.bits > to { "trunc" } else { self.r.pick(&["sext", "sext", "zext"]) };
        let name = self.line(format!("{how}.i{to} {}", x.name));
        let all = x.all.iter().map(|v| if how == "zext" { unsigned(*v, x.bits) } else { cut(*v, to) }).collect();
        Number { name, bits: to, all }
    }
    fn changed(&mut self, x: &Number) -> Number {
        let bits = x.bits;
        let (op, k) = match self.r.below(8) {
            0 => ("shl", self.r.range(1, 3) as i64),
            1 => ("lshr", self.r.range(1, bits as usize - 1) as i64),
            2 => ("ashr", self.r.range(1, 3) as i64),
            3 => ("mul", self.r.pick(&[-3, -2, -1, 2, 3, 4])),
            4 => ("and", self.r.pick(&[3, 7, 12, 15, 31, -4])),
            5 => ("xor", self.r.pick(&[-1, 1, 3, -8])),
            _ => (self.r.pick(&["add", "sub"]), self.r.range(1, 40) as i64 - 20),
        };
        let by = self.constant(bits, k);
        let name = self.line(format!("{op} {}, {by}", x.name));
        let all = x.all.iter().map(|v| {
            let of = match op {
                "shl" => v << k,
                "lshr" => unsigned(*v, bits) as u64 as i64 >> k,
                "ashr" => v >> k,
                "mul" => v.wrapping_mul(k),
                "and" => v & k,
                "xor" => v ^ k,
                "add" => v.wrapping_add(k),
                _ => v.wrapping_sub(k),
            };
            cut(if op == "lshr" && bits == 64 { (*v as u64 >> k) as i64 } else { of }, bits)
        }).collect();
        Number { name, bits, all }
    }
    fn index(&mut self, from: &[Number]) -> Number {
        let mut x = from[self.r.below(from.len())].clone();
        for _ in 0..self.r.below(3) {
            if self.r.chance(35) {
                let to = self.r.pick(&[8, 16, 32, 64]);
                x = self.cast(&x, to);
            }
            x = self.changed(&x);
        }
        if self.r.chance(20) {
            let other = from[self.r.below(from.len())].clone();
            let other = self.cast(&other, x.bits);
            let name = self.line(format!("add {}, {}", x.name, other.name));
            let all = x.all.iter().zip(&other.all).map(|(a, b)| cut(a.wrapping_add(*b), x.bits)).collect();
            x = Number { name, bits: x.bits, all };
        }
        self.cast(&x, 64)
    }
    fn place(&mut self, base: &str, room: i64, from: &[Number], size: i64) -> Option<(String, i64)> {
        let mut far = vec![0i64; self.many];
        let mut at = base.to_string();
        let parts = self.r.range(1, 2);
        for part in 0..parts {
            let x = self.index(from);
            let scale = self.r.pick(&[1, 2, 4, 4, 8]);
            let sum: Vec<i64> = far.iter().zip(&x.all).map(|(a, b)| a.wrapping_add(b.wrapping_mul(scale))).collect();
            let (least, most) = (*sum.iter().min()?, *sum.iter().max()?);
            if x.all.iter().any(|v| v.unsigned_abs() > 1 << 20) || most - least + size > room {
                return if part == 0 { None } else { Some((at, 0)) }.filter(|_| far.iter().all(|x| *x >= 0 && x + size <= room));
            }
            let step = if self.r.chance(80) { size } else { 1 };
            let (low, high) = (-least, room - size - most);
            let here = low + self.r.below((high - low + 1) as usize) as i64;
            let here = if (here + least) - (here + least) % step >= 0 { here - (here + least) % step } else { here };
            let split = if self.r.chance(40) { self.r.range(0, 64) as i64 * 4 - 128 } else { 0 };
            at = self.line(format!("addr {at} + {} * {scale} + {}", x.name, here - split));
            if split != 0 {
                at = self.line(format!("addr {at} + {split}"));
            }
            far = sum.iter().map(|v| v + here).collect();
        }
        Some((at, if far.iter().all(|x| x % size == 0) { size } else { 1 }))
    }
}

pub fn generate(seed: u64) -> Case {
    let mut t = Text { r: Rng::new(seed), lines: vec![], next: 1000, many: 0 };
    let depth = t.r.range(1, 2);
    let mut loops = vec![];
    for _ in 0..depth {
        let bits = t.r.pick(&[8u32, 8, 16, 32, 32]);
        let (turns, step) = (t.r.range(1, 9) as i64, t.r.pick(&[1i64, 1, 1, 2, 3, -1, -2]));
        let first = if t.r.chance(15) { cut(1 << (bits - 1), bits) + 40 } else { t.r.range(0, 60) as i64 - 40 };
        loops.push((bits, first, step, turns));
    }
    let mut counts: Vec<Vec<i64>> = vec![vec![]; depth + 1];
    let turns = loops.iter().map(|l| l.3).product::<i64>();
    let less = t.r.pick(&[8i64, 8, 0, 15, 20]);
    for k in 0..turns {
        for x in 0..16 {
            let mut rest = k;
            for (at, l) in loops.iter().enumerate() {
                counts[at].push(l.1 + rest % l.3 * l.2);
                rest /= l.3;
            }
            counts[depth].push(x - less);
        }
    }
    t.many = counts[0].len();
    let given_bits = t.r.pick(&[8u32, 16, 32]);
    let given = Number { name: "v9".into(), bits: given_bits, all: counts[depth].clone() };
    let mut head = vec![format!("  v2 = slotaddr s0+0\n  v3 = iconst.i64 {SLOT}\n  memcopy v2, v0, v3 align 4\n  v4 = addr v0 + {}\n  v5 = load.i{given_bits} v0 + {GIVEN} align 4\n  v6 = iconst.i{given_bits} 15\n  v7 = and v5, v6\n  v8 = iconst.i{given_bits} {less}\n  v9 = sub v7, v8\n  v10 = iconst.i32 0", GIVEN - REACH - 4)];
    let mut names = vec![given];
    let mut enters = String::from("v10");
    for (k, l) in loops.iter().enumerate() {
        head.push(format!("  v{} = iconst.i{} {}\n  v{} = iconst.i{} {}\n  v{} = iconst.i{} {}", 20 + k, l.0, l.1, 30 + k, l.0, l.2, 40 + k, l.0, l.1 + l.2 * l.3));
        names.push(Number { name: format!("v{}", 50 + k), bits: l.0, all: counts[k].clone() });
    }
    names.push(Number { name: format!("v{}", 50 + depth - 1), ..names[depth].clone() });
    enters.push_str(", v20");
    let mut kept = "v60".to_string();
    let mut read: Vec<String> = vec!["v60".into()];
    let mut placed: Vec<(String, i64, i64)> = vec![];
    for _ in 0..t.r.range(3, 7) {
        let size = t.r.pick(&[1i64, 2, 4, 4]);
        let again = placed.iter().filter(|p| p.1 == size).cloned().collect::<Vec<_>>();
        let (at, align) = if !again.is_empty() && t.r.chance(35) {
            let (at, _, align) = again[t.r.below(again.len())].clone();
            (at, align)
        } else {
            let (base, room) = t.r.pick(&[("v2", SLOT), ("v2", SLOT), ("v0", REACH), ("v4", REACH)]);
            let Some((at, align)) = t.place(base, room, &names, size) else { continue };
            let align = align.max(1);
            placed.push((at.clone(), size, align));
            (at, align)
        };
        let bits = size as u32 * 8;
        if t.r.chance(50) {
            let of = if t.r.chance(30) { "v60".into() } else { read[t.r.below(read.len())].clone() };
            let v = if t.r.chance(40) { let k = t.r.range(0, 99) as i64; t.constant(bits, k) } else if bits == 32 { of } else { t.line(format!("trunc.i{bits} {of}")) };
            t.lines.push(format!("  store {v}, {at} align {align}"));
        } else {
            let v = t.line(format!("load.i{bits} {at} align {align}"));
            let v = if bits == 32 { v } else { let how = t.r.pick(&["sext", "zext"]); t.line(format!("{how}.i32 {v}")) };
            read.push(v.clone());
            let k = t.constant(32, 0x0101_6f35);
            let more = t.line(format!("mul {kept}, {k}"));
            kept = t.line(format!("xor {more}, {v}"));
        }
    }
    let body = t.lines.join("\n");
    let tail = |k: usize| format!("  v{} = add v{}, v{}\n  v{} = cmp.ne v{}, v{}", 70 + k, 50 + k, 30 + k, 80 + k, 70 + k, 40 + k);
    let ends = "  v90 = iconst.i32 0
  v91 = iconst.i64 1
  v92 = iconst.i64 0
  jump b5(v92, v90)
b5(v93: i64, v94: i32):
  v95 = addr v2 + v93 * 4 + 0
  v96 = load.i32 v95 align 4
  v97 = iconst.i32 16777619
  v98 = mul v94, v97
  v99 = xor v98, v96
  v100 = add v93, v91
  v101 = iconst.i64 32
  v102 = cmp.ult v100, v101
  br v102, b5(v100, v99), b6
b6:
  v103 = xor v99, v61
  v104 = zext.i64 v103
  ret v104
}";
    let inner = loops[0].0;
    let blocks = if depth == 1 {
        format!("  jump b1({enters})\nb1(v60: i32, v50: i{inner}):\n{body}\n{}\n  br v80, b1({kept}, v70), b4({kept})\nb4(v61: i32):\n{ends}", tail(0))
    } else {
        format!("  jump b1(v10, v21)\nb1(v62: i32, v51: i{}):\n  jump b2(v62, v20)\nb2(v60: i32, v50: i{inner}):\n{body}\n{}\n  br v80, b2({kept}, v70), b3({kept})\nb3(v63: i32):\n{}\n  br v81, b1(v63, v71), b4(v63)\nb4(v61: i32):\n{ends}", loops[1].0, tail(0), tail(1))
    };
    let text = format!("func @main(v0: ptr) -> i64 export {{\n  slot s0 {SLOT} align 4\nb0:\n{}\n{blocks}\n", head.join("\n"));
    let module = parse_module(&text).unwrap_or_else(|e| panic!("{seed}: {e:?}\n{text}"));
    let entry = module.find("main").unwrap();
    let mut r = Rng::new(!seed);
    Case { module, entry, mem: (0..MEM_SIZE).map(|_| r.next() as u8).collect() }
}
