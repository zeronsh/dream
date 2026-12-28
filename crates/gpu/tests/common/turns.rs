use super::slices::{Kernel, Use, kernel};
use dream_interp::rng::Rng;

struct Text {
    r: Rng,
    text: String,
    next: u32,
    is_wide: bool,
}

impl Text {
    fn line(&mut self, text: String) -> String {
        self.next += 1;
        self.text += &format!("  v{} = {text}\n", self.next);
        format!("v{}", self.next)
    }
    fn whole(&mut self, k: i64) -> String {
        self.line(format!("iconst.i32 {k}"))
    }
    fn put(&mut self, text: &str) {
        self.text += text;
        self.text += "\n";
    }
    fn load(&mut self, list: &str, index: &str, words: u32, word: u32) -> String {
        let wide = self.line(format!("zext.i64 {index}"));
        let at = self.line(format!("addr {list} + {wide} * {} + 0", words * 4));
        self.line(format!("load.i32 {at} + {} align 4", word * 4))
    }
    fn mixed(&mut self, a: &str, b: &str) -> String {
        let op = self.r.pick(&["add", "xor", "sub", "mul", "umax"]);
        self.line(format!("{op} {a}, {b}"))
    }
    fn part_of(&mut self, x: &str) -> String {
        let d = if self.is_wide { self.r.pick(&[3, 255, 641, 4096, 21845, 65535, 65537]) } else { self.r.pick(&[3, 3, 5, 6, 7, 9, 10, 16, 129, 255]) };
        let d = self.whole(d);
        let op = self.r.pick(&["udiv", "urem"]);
        self.line(format!("{op} {x}, {d}"))
    }
    fn small(&mut self, x: &str) -> String {
        let k = self.r.pick(&[255, 1023, 65535, 65536, 65537, 131071]);
        let k = self.whole(k);
        let op = self.r.pick(&["and", "umin"]);
        let x = self.line(format!("{op} {x}, {k}"));
        if self.r.chance(30) {
            let k = self.r.pick(&[1, 7, 65535]);
            let k = self.whole(k);
            return self.line(format!("add {x}, {k}"));
        }
        x
    }
}

pub fn generate(seed: u64) -> Kernel {
    let mut t = Text { r: Rng::new(seed ^ 0x7475_726e), text: String::new(), next: 100, is_wide: false };
    t.is_wide = t.r.chance(20);
    let parts = t.r.range(1, 7) as u32;
    let items = t.r.range(1, 24) as u32;
    let others = if t.r.chance(60) { items } else { t.r.range(1, 24) as u32 };
    let bad = t.r.pick(&[0, 0, 8, 25, 60]);
    let mut table = vec![];
    for _ in 0..parts {
        let first = t.r.below(items as usize + 1) as u32;
        let count = t.r.below((items - first) as usize + 1) as u32;
        let (first, count) = if t.r.chance(bad) {
            t.r.pick(&[(first, items - first + 1), (items + 1, 0), (first, u32::MAX), (u32::MAX, 1), (u32::MAX - 1, 3), (first + 1, u32::MAX), (items, 1), (1 << 31, 1 << 31)])
        } else if t.r.chance(25) {
            (first, 0)
        } else {
            (first, count)
        };
        table.extend([first, count, t.r.next() as u32, t.r.below(9) as u32]);
    }
    let whole = "v0: i32, v1: ptr noalias nonnull, v2: ptr noalias nonnull align 4, v3: ptr noalias nonnull align 4, v4: ptr noalias nonnull align 4, v5: ptr noalias nonnull align 4";
    t.text = format!("func @shader({whole}) {{\nb0:\n  v6 = load.i32 v1 + 0 align 4\n  v7 = cmp.ult v0, v6\n  br v7, b1, b99\nb1:\n  v8 = load.i32 v1 + 8 align 4\n  v9 = load.i32 v1 + 12 align 4\n  v10 = load.i32 v1 + 16 align 4\n  v11 = load.i32 v1 + 20 align 4\n  v12 = iconst.i32 0\n  v13 = iconst.i32 1\n  v14 = cmp.ne v8, v12\n");
    let fixed = t.r.chance(35);
    let last = if fixed { t.whole(parts as i64) } else { "v8".into() };
    t.put(if fixed { "  jump b2(v12, v11, v12)" } else { "  br v14, b2(v12, v11, v12), b90(v11, v12)" });
    t.put("b2(v20: i32, v21: i32, v22: i32):");
    let goes_round = t.r.chance(10);
    if goes_round {
        let k = t.whole(3);
        let on = t.line(format!("cmp.ne v20, {k}"));
        t.put(&format!("  br {on}, b3, b9(v21, v22)\nb3:"));
    }
    if t.r.chance(30) {
        let x = if t.r.chance(60) { "v20".into() } else { t.small("v21") };
        let own = t.part_of(&x);
        let own = t.mixed(&own, "v22");
        t.put(&format!("  jump b4({own})"));
    } else {
        t.put("  jump b4(v22)");
    }
    t.put("b4(v23: i32):");
    let first = t.load("v3", "v20", 4, 0);
    let count = t.load("v3", "v20", 4, 1);
    let salt = t.load("v3", "v20", 4, 2);
    let few = t.load("v3", "v20", 4, 3);
    let end = t.line(format!("add {first}, {count}"));
    let is_whole = t.line(format!("cmp.ule {first}, {end}"));
    t.put(&format!("  check.overflow {is_whole}"));
    let fits = t.line(format!("cmp.ule {end}, v9"));
    t.put(&format!("  check.bounds {fits}"));
    if t.r.chance(50) {
        let fits = t.line(format!("cmp.ule {end}, v10"));
        t.put(&format!("  check.bounds {fits}"));
    }
    if t.r.chance(8) {
        t.put(&format!("  store {salt}, v2 + 4 align 4"));
    }
    if t.r.chance(8) {
        let k = t.whole(8);
        let on = t.line(format!("cmp.ult {few}, {k}"));
        t.put(&format!("  check.assert {on}"));
    }
    let is_late = t.r.chance(50);
    let on = if !is_late && t.r.chance(15) {
        t.line(format!("cmp.ne {few}, v12"))
    } else if t.r.chance(80) {
        t.line(format!("cmp.ne {count}, v12"))
    } else {
        t.line(format!("cmp.ult {first}, {end}"))
    };
    t.put(&format!("  br {on}, b5({first}, {salt}), b8({salt})\nb5(v30: i32, v31: i32):"));
    if !is_late {
        let on = t.line(format!("cmp.ne v30, {end}"));
        t.put(&format!("  br {on}, b6, b8(v31)\nb6:"));
    }
    let list = t.r.pick(&["v4", "v4", "v5"]);
    if list == "v5" {
        let fits = t.line("cmp.ult v30, v10".into());
        t.put(&format!("  check.bounds {fits}"));
    }
    let item = t.load(list, "v30", 1, 0);
    let item = if t.r.chance(25) { t.part_of(&item) } else if t.r.chance(30) { let x = t.small(&item); t.part_of(&x) } else { item };
    let sum = t.mixed("v31", &item);
    if t.r.chance(35) {
        let bit = t.line(format!("and {item}, v13"));
        let is = t.line(format!("cmp.eq {bit}, v12"));
        t.put(&format!("  br {is}, b7({sum}), b7(v31)\nb7(v32: i32):"));
    } else {
        t.put(&format!("  jump b7({sum})\nb7(v32: i32):"));
    }
    let next = t.line("add v30, v13".into());
    if is_late {
        let how = t.r.pick(&["ult", "ne"]);
        let on = t.line(format!("cmp.{how} {next}, {end}"));
        t.put(&format!("  br {on}, b5({next}, v32), b8(v32)"));
    } else {
        t.put(&format!("  jump b5({next}, v32)"));
    }
    t.put("b8(v33: i32):");
    let mut sum = t.mixed("v33", "v21");
    for _ in 0..t.r.below(3) {
        let with = t.r.pick(&["v23", "v20", &salt, &few, &count]).to_string();
        sum = t.mixed(&sum, &with);
    }
    if t.r.chance(8) {
        let x = t.load("v3", "v20", 4, 2);
        sum = t.mixed(&sum, &x);
    }
    if t.r.chance(12) {
        let on = t.line(format!("cmp.ne {count}, v12"));
        let at = t.line(format!("select {on}, {first}, v12"));
        let x = t.load("v4", &at, 1, 0);
        sum = t.mixed(&sum, &x);
    }
    if t.r.chance(5) {
        t.put(&format!("  store {sum}, v2 + 8 align 4"));
    }
    if t.r.chance(20) {
        let k = t.whole(5);
        let on = t.line(format!("cmp.ult {few}, {k}"));
        let other = t.mixed(&sum, "v20");
        t.put(&format!("  br {on}, b9({sum}, {first}), b9({other}, v23)"));
    } else {
        t.put(&format!("  jump b9({sum}, v23)"));
    }
    t.put("b9(v40: i32, v41: i32):");
    let next = t.line("add v20, v13".into());
    let how = t.r.pick(&["ult", "ult", "ne", "uge"]);
    let on = t.line(format!("cmp.{how} {next}, {last}"));
    let (again, out) = (format!("b2({next}, v40, v41)"), "b90(v40, v41)");
    t.put(&if how == "uge" { format!("  br {on}, {out}, {again}") } else { format!("  br {on}, {again}, {out}") });
    t.put("b90(v50: i32, v51: i32):\n  store v50, v2 + 0 align 4\n  store v51, v2 + 12 align 4\n  jump b99\nb99:\n  ret\n}");
    let bytes = |all: &[u32]| all.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
    let table = bytes(&table);
    let mut random = |n: u32| bytes(&(0..n).map(|_| t.r.next() as u32 >> t.r.pick(&[0, 0, 8, 15, 16, 17, 28])).collect::<Vec<_>>());
    let (one, two) = (random(items), random(others));
    let start = random(1);
    let start = u32::from_le_bytes(start.try_into().unwrap());
    let mut k = kernel(&t.text, 1, 1, &[(Use::Own, 4, &[0; 16]), (Use::Read, 16, &table), (Use::Read, 4, &one), (Use::Read, 4, &two)], &[start]);
    k.turns = false;
    k
}
