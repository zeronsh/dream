use super::last::Text;
use super::slices::{Kernel, Use, kernel};
use dream_interp::rng::Rng;

const EACH: u32 = 4;
const VALUES: usize = 5;
const LIST: &str = "v8";
const TABLE: &str = "v9";

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Good,
    OneBad,
    Wild,
}

struct Writer {
    t: Text,
    r: Rng,
    kind: Kind,
    sum: String,
    real: String,
    depth: u32,
}

fn end(r: &mut Rng, len: u32) -> u32 {
    let near = r.below(4) as u32;
    r.pick(&[0, 0, 1, len.wrapping_sub(1), len.wrapping_sub(1), len, len.wrapping_add(1), len.wrapping_sub(2), u32::MAX, u32::MAX - near, 1 << 31, (1 << 31) - 1, 1 << 30, (u32::MAX / 3).wrapping_add(near), near])
}

impl Writer {
    fn value(&mut self) -> String {
        format!("v{}", 10 + self.r.below(VALUES))
    }
    fn mix(&mut self, x: &str) {
        let op = self.r.pick(&["add", "xor", "sub", "umax", "umin"]);
        let sum = self.t.line(format!("{op} {}, {x}", self.sum));
        let three = self.t.whole(self.r.pick(&[3, 5, 0x9e37_79b1]));
        self.sum = self.t.line(format!("mul {sum}, {three}"));
    }
    fn add(&mut self, a: &str, b: &str) -> String {
        let op = if self.r.chance(50) { "ck.uadd" } else { "add" };
        self.t.line(if self.r.chance(80) { format!("{op} {a}, {b}") } else { format!("{op} {b}, {a}") })
    }
    fn times(&mut self, a: &str, k: u32) -> String {
        if k.is_power_of_two() && self.r.chance(50) {
            let by = self.t.whole(k.trailing_zeros());
            return self.t.line(format!("shl {a}, {by}"));
        }
        let by = self.t.whole(k);
        let op = if self.r.chance(50) { "ck.umul" } else { "mul" };
        self.t.line(format!("{op} {a}, {by}"))
    }
    fn follow(&mut self, x: &str) {
        match self.r.below(5) {
            0 => self.mix(x),
            1 => {
                self.t.less(x, TABLE);
                _ = self.t.load("v4", x);
            }
            2 => {
                let kept = if self.r.chance(50) { self.t.line("add v9, v90".into()) } else { self.value() };
                let at = self.t.line(format!("umin {x}, {kept}"));
                self.t.less(&at, TABLE);
                let y = self.t.load("v4", &at);
                self.mix(&y);
            }
            _ => {
                self.t.less(x, TABLE);
                let y = self.t.load("v4", x);
                self.mix(&y);
            }
        }
    }
    fn corners(&mut self) {
        let times = self.r.pick(&[1u32, 2, 3, 3, 3, 4]);
        let (first, reads) = (if self.r.chance(75) { "v0".to_string() } else { self.value() }, self.r.range(1, 5) as u32);
        let base = self.times(&first, times);
        let mut got = vec![];
        let is_split = self.r.chance(50);
        for c in 0..reads {
            let more = self.t.whole(c % times.max(2));
            let at = self.add(&base, &more);
            self.t.less(&at, LIST);
            let x = self.t.load("v3", &at);
            if is_split { got.push(x) } else { self.follow(&x) }
        }
        for x in got {
            self.follow(&x);
        }
    }
    fn held(&mut self) {
        let of = self.r.pick(&[1u32, 1, 2]);
        let reach = self.t.whole(self.r.range(0, 6) as u32);
        let first = if self.r.chance(60) { "v0".to_string() } else { self.value() };
        let (row, by) = (self.r.chance(60), self.r.range(1, 4) as u32);
        let most = match self.r.below(if row { 6 } else { 3 }) {
            0 | 1 => self.t.line(format!("add {}, v90", if of == 1 { LIST } else { TABLE })),
            2 => self.value(),
            3 => self.t.whole(u32::MAX - by),
            k => self.t.whole(k as u32 - 4),
        };
        let base = match self.r.below(3) {
            0 => self.value(),
            1 => "v0".to_string(),
            _ => self.t.whole(self.r.below(3) as u32),
        };
        let times = if self.r.chance(50) { "v92".to_string() } else { self.value() };
        let (scaled, moves) = (self.r.chance(50), self.r.chance(15));
        self.turns(&|w, i| {
            let from = w.t.line(format!("add {first}, {i}"));
            let part = if w.r.chance(50) {
                let up = w.t.line(format!("umax {from}, {reach}"));
                w.t.line(format!("sub {up}, {reach}"))
            } else {
                let least = w.t.line(format!("umin {from}, {reach}"));
                w.t.line(format!("sub {from}, {least}"))
            };
            let most = if moves { w.t.line(format!("add {most}, {i}")) } else { most.clone() };
            let mut at = w.t.line(format!("umin {part}, {most}"));
            if row {
                if scaled {
                    at = w.t.line(format!("mul {at}, {times}"));
                }
                at = w.t.line(format!("add {at}, {base}"));
            }
            w.t.less(&at, if of == 1 { LIST } else { TABLE });
            let x = w.t.load(if of == 1 { "v3" } else { "v4" }, &at);
            w.mix(&x);
        });
    }
    fn row(&mut self) {
        let zeros = self.r.range(1, 5) as u32;
        let from = if self.r.chance(50) { "v0".to_string() } else { self.value() };
        let base = match self.r.below(3) {
            0 => {
                let mask = self.t.whole(u32::MAX << zeros);
                self.t.line(format!("and {from}, {mask}"))
            }
            1 => self.times(&from, 1 << zeros),
            _ => {
                let up = self.times(&from, 1 << zeros);
                let more = self.t.whole(1 << (zeros + self.r.below(2) as u32));
                self.add(&up, &more)
            }
        };
        let reach = if self.r.chance(70) { 1 << zeros } else { (1 << zeros) + 3 };
        for _ in 0..self.r.range(2, 6) {
            let more = self.t.whole(self.r.below(reach) as u32);
            let op = if self.r.chance(70) { "add" } else { "or" };
            let at = self.t.line(format!("{op} {base}, {more}"));
            self.t.less(&at, LIST);
            let x = self.t.load("v3", &at);
            self.mix(&x);
        }
    }
    fn part(&mut self) {
        let start = if self.r.chance(50) { "v0".to_string() } else { self.value() };
        let is_asked_first = self.r.chance(30);
        self.turns(&|w, i| {
            let at = w.add(&start, i);
            if is_asked_first {
                let fits = w.t.line(format!("cmp.ult {at}, v8"));
                let (yes, no) = (w.t.block(), w.t.block());
                let was = w.sum.clone();
                w.t.put(&format!("  br {fits}, b{yes}, b{no}({was})\nb{yes}:"));
                let x = w.t.load("v3", &at);
                w.mix(&x);
                let both = w.t.block();
                w.t.put(&format!("  jump b{no}({})\nb{no}(v{both}: i32):", w.sum));
                w.sum = format!("v{both}");
            } else {
                w.t.less(&at, LIST);
                let x = w.t.load("v3", &at);
                w.follow(&x);
            }
        });
    }
    fn turns(&mut self, body: &dyn Fn(&mut Writer, &str)) {
        let most = self.t.whole(self.r.range(0, 9) as u32);
        let count = match self.r.below(4) {
            0 => most,
            1 => {
                let of = self.value();
                self.t.line(format!("umin {of}, {most}"))
            }
            2 => {
                let of = self.r.pick(&[LIST, TABLE, "v0"]);
                self.t.line(format!("umin {of}, {most}"))
            }
            _ => self.t.whole(self.r.below(3) as u32),
        };
        let (head, inside, out) = (self.t.block(), self.t.block(), self.t.block());
        let (i, held, idle) = (self.t.block(), self.t.block(), self.t.block());
        self.t.put(&format!("  jump b{head}(v91, {}, v0)\nb{head}(v{i}: i32, v{held}: i32, v{idle}: i32):", self.sum));
        let goes = self.t.line(format!("cmp.ult v{i}, {count}"));
        self.t.put(&format!("  br {goes}, b{inside}, b{out}\nb{inside}:"));
        self.sum = format!("v{held}");
        let real = self.real.clone();
        body(self, &format!("v{i}"));
        self.real = real;
        if self.r.chance(20) {
            let stay = self.t.block();
            let odd = self.t.whole(self.r.below(4) as u32);
            let low = self.t.line(format!("and {}, {odd}", self.sum));
            let is = self.t.line(format!("cmp.eq {low}, {odd}"));
            let (after, both, kept) = (self.t.block(), self.t.block(), self.t.block());
            self.t.put(&format!("  br {is}, b{after}, b{stay}\nb{stay}:"));
            let (next, more) = (self.t.line(format!("add v{i}, v92")), self.t.line(format!("add v{idle}, v{i}")));
            self.t.put(&format!("  jump b{head}({next}, {}, {more})\nb{out}:\n  jump b{both}(v{held})\nb{after}:\n  jump b{both}({})\nb{both}(v{kept}: i32):", self.sum, self.sum));
            self.sum = format!("v{kept}");
            return;
        }
        let (next, more) = (self.t.line(format!("add v{i}, v92")), self.t.line(format!("add v{idle}, v{i}")));
        self.t.put(&format!("  jump b{head}({next}, {}, {more})\nb{out}:", self.sum));
        self.sum = format!("v{held}");
    }
    fn same_place(&mut self) {
        let away = self.value();
        let there = self.t.line(format!("add v0, {away}"));
        let other = self.t.line(format!("sub {there}, {away}"));
        let (a, b) = if self.r.chance(50) { ("v0".to_string(), other) } else { (other, "v0".to_string()) };
        let part = self.r.below(3) * 4;
        let place = |w: &mut Writer, at: &str| {
            w.t.less(at, "v7");
            let wide = w.t.line(format!("zext.i64 {at}"));
            w.t.line(format!("addr v2 + {wide} * {} + 0", EACH * 4))
        };
        let (p, q) = (place(self, &a), place(self, &b));
        let was = self.t.line(format!("load.i32 {q} + {part} align 4"));
        self.t.put(&format!("  store {}, {p} + {part} align 4", self.sum));
        let now = self.t.line(format!("load.i32 {q} + {part} align 4"));
        let more = self.t.line(format!("xor {now}, {was}"));
        self.t.put(&format!("  store {more}, {q} + {} align 4", (part + 4) % 12));
        let seen = self.t.line(format!("load.i32 {p} + {} align 4", (part + 4) % 12));
        self.mix(&seen);
        let twice = self.value();
        let again = self.t.line(format!("xor {twice}, v91"));
        for at in [twice, again] {
            let low = self.t.line(format!("umin {at}, v0"));
            self.t.less(&low, LIST);
            let x = self.t.load("v3", &low);
            self.mix(&x);
        }
    }
    fn floats(&mut self) {
        let base = self.times("v0", 2);
        let mut all = vec![];
        for c in 0..2u32 {
            let more = self.t.whole(c);
            let at = self.add(&base, &more);
            self.t.less(&at, LIST);
            all.push(self.t.load("v3", &at));
        }
        let seven = self.t.whole(7);
        let small: Vec<String> = all.iter().chain(&["v0".to_string(), "v10".to_string()]).cloned().collect::<Vec<_>>().iter().map(|x| {
            let low = self.t.line(format!("and {x}, {seven}"));
            self.t.line(format!("uitofp.f32 {low}"))
        }).collect();
        let none = self.t.line("fconst.f32 0x0".into());
        let mut parts = vec![self.real.clone()];
        for _ in 0..self.r.range(1, 5) {
            let mut pick = || if self.r.chance(12) { none.clone() } else { small[self.r.below(small.len())].clone() };
            let (a, b) = (pick(), pick());
            parts.push(self.t.line(format!("fmul {a}, {b}")));
        }
        while parts.len() > 1 {
            let (a, b) = (parts.swap_remove(self.r.below(parts.len())), parts.swap_remove(self.r.below(parts.len())));
            let op = self.r.pick(&["fadd", "fadd", "fsub"]);
            parts.push(self.t.line(format!("{op} {a}, {b}")));
        }
        self.real = parts.remove(0);
    }
    fn unread(&mut self) {
        let at = self.value();
        let at = if self.r.chance(50) { at } else { self.t.line(format!("umin {at}, v0")) };
        self.t.less(&at, TABLE);
        let x = self.t.load("v4", &at);
        let y = self.t.line(format!("add {x}, v92"));
        _ = self.t.line(format!("mul {y}, {x}"));
    }
    fn only_if(&mut self) {
        let (a, b) = (self.value(), self.r.pick(&["v0", LIST, TABLE, "v90", "v91"]).to_string());
        let how = self.r.pick(&["ult", "eq", "ugt", "ne"]);
        let is = self.t.line(format!("cmp.{how} {a}, {b}"));
        let (yes, on) = (self.t.block(), self.t.block());
        let (was, real) = (self.sum.clone(), self.real.clone());
        self.t.put(&format!("  br {is}, b{yes}, b{on}({was}, {real})\nb{yes}:"));
        self.statements(2);
        let (sum, all) = (self.t.block(), self.t.block());
        self.t.put(&format!("  jump b{on}({}, {})\nb{on}(v{sum}: i32, v{all}: f32):", self.sum, self.real));
        (self.sum, self.real) = (format!("v{sum}"), format!("v{all}"));
    }
    fn quietly_if(&mut self) {
        let (a, b) = (self.value(), self.r.pick(&["v0", LIST, TABLE, "v91"]).to_string());
        let how = self.r.pick(&["ult", "eq", "uge", "ne"]);
        let is = self.t.line(format!("cmp.{how} {a}, {b}"));
        let (yes, on) = (self.t.block(), self.t.block());
        self.t.put(&if self.r.chance(50) { format!("  br {is}, b{yes}, b{on}\nb{yes}:") } else { format!("  br {is}, b{on}, b{yes}\nb{yes}:") });
        let sum = self.sum.clone();
        match self.r.below(3) {
            0 => self.unread(),
            _ => self.t.put(&format!("  store {sum}, v95 + 0 align 4")),
        }
        self.t.put(&format!("  jump b{on}\nb{on}:"));
        let now = self.t.line("load.i32 v95 + 0 align 4".into());
        self.mix(&now);
    }
    fn statements(&mut self, most: usize) {
        self.depth += 1;
        for _ in 0..self.r.range(1, most) {
            match self.r.below(if self.depth < 3 { 13 } else { 11 }) {
                0..3 => self.corners(),
                3 | 4 => self.held(),
                5 => self.row(),
                6 => self.part(),
                7 => self.same_place(),
                8 => self.floats(),
                9 => self.unread(),
                10 => self.quietly_if(),
                _ => self.only_if(),
            }
        }
        self.depth -= 1;
    }
}

pub fn generate(seed: u64) -> Kernel {
    let mut r = Rng::new(seed ^ 0x656e_6473);
    let kind = [Kind::Good, Kind::Good, Kind::OneBad, Kind::OneBad, Kind::Wild][r.below(5)];
    let runs = r.pick(&[1u32, 1, 2, 3, 5, 8, 9]);
    let group = r.pick(&[1u32, 1, 2, 4]);
    let mut w = Writer { t: Text { text: String::new(), next: 100 }, r, kind, sum: "v10".into(), real: "v93".into(), depth: 0 };
    w.statements(4);
    let text = format!(
        "func @shader(v0: i32, v1: ptr noalias nonnull, v2: ptr noalias nonnull align 4, v3: ptr noalias nonnull align 4, v4: ptr noalias nonnull align 4) {{
b0:
  v6 = load.i32 v1 + 0 align 4
  v5 = cmp.ult v0, v6
  br v5, b1, b2
b1:
  v7 = load.i32 v1 + 4 align 4
  v8 = load.i32 v1 + 8 align 4
  v9 = load.i32 v1 + 12 align 4
  v10 = load.i32 v1 + 16 align 4
  v11 = load.i32 v1 + 20 align 4
  v12 = load.i32 v1 + 24 align 4
  v13 = load.i32 v1 + 28 align 4
  v14 = load.i32 v1 + 32 align 4
  v90 = iconst.i32 -1
  v91 = iconst.i32 0
  v92 = iconst.i32 1
  v93 = fconst.f32 0x0
  v94 = zext.i64 v0
  v95 = addr v2 + v94 * {} + 0
{}  store {}, v95 + 8 align 4
  v97 = fptosi.i32 {}
  store v97, v95 + 12 align 4
  jump b2
b2:
  ret
}}",
        EACH * 4,
        w.t.text,
        w.sum,
        w.real
    );
    let (mut r, kind) = (w.r, w.kind);
    let needed = r.pick(&[runs * 3, runs * 3, runs * 4, runs * 5 + 4, 40]);
    let list = match kind {
        Kind::Good => needed + r.below(2) as u32,
        Kind::OneBad => needed.saturating_sub(r.below(3) as u32),
        Kind::Wild => r.pick(&[0, 1, 1, 2, runs, runs * 3 - 1, needed]),
    };
    let table = if kind == Kind::Wild { r.pick(&[0u32, 1, 1, 2, 7]) } else { r.pick(&[1u32, 1, 2, 5, 12]) };
    let mut places: Vec<u32> = (0..list).map(|_| if kind == Kind::Wild && r.chance(30) { end(&mut r, table) } else { r.pick(&[0, table.saturating_sub(1), r.clone().below(table.max(1) as usize) as u32]) }).collect();
    if kind == Kind::OneBad && !places.is_empty() && r.chance(70) {
        let at = r.pick(&[0, places.len() - 1, r.clone().below(places.len())]);
        places[at] = r.pick(&[table, table + 1, u32::MAX, 1 << 31, 1 << 30, u32::MAX - 1]);
    }
    let values: Vec<u32> = (0..VALUES)
        .map(|_| match kind {
            Kind::Good => r.below(list.min(table).max(1) as usize) as u32,
            _ if r.chance(if kind == Kind::OneBad { 80 } else { 40 }) => r.below(table.max(1) as usize) as u32,
            _ => {
                let of = r.pick(&[list, table]);
                end(&mut r, of)
            }
        })
        .collect();
    let bytes = |all: &[u32]| all.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
    let table: Vec<u32> = (0..table).map(|_| r.next() as u32).collect();
    let mut k = kernel(&text, runs, group, &[(Use::Own, EACH * 4, &vec![0; (runs * EACH * 4) as usize]), (Use::Read, 4, &bytes(&places)), (Use::Read, 4, &bytes(&table))], &values);
    k.turns = false;
    k
}
