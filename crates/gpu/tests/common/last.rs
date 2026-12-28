use super::slices::{Kernel, Use, kernel};
use dream_interp::rng::Rng;

const FREE: u32 = 0;
const READS_WHERE_IT_SAYS: u32 = 1;
const READS_WHERE_A_PART_SAYS: u32 = 2;
const WRITES_WHERE_A_PART_SAYS: u32 = 3;
const TURNS_AS_OFTEN: u32 = 4;
const ASKS_AGAIN: u32 = 5;
const CHOOSES_WHERE: u32 = 6;
const KINDS: usize = 7;

pub struct Text {
    pub text: String,
    pub next: u32,
}

impl Text {
    pub fn line(&mut self, text: String) -> String {
        self.next += 1;
        self.text += &format!("  v{} = {text}\n", self.next);
        format!("v{}", self.next)
    }
    pub fn whole(&mut self, k: u32) -> String {
        self.line(format!("iconst.i32 {}", k as i32))
    }
    pub fn put(&mut self, text: &str) {
        self.text += text;
        self.text += "\n";
    }
    pub fn block(&mut self) -> u32 {
        self.next += 1;
        self.next
    }
    pub fn place(&mut self, of: &str, at: &str) -> String {
        let wide = self.line(format!("zext.i64 {at}"));
        self.line(format!("addr {of} + {wide} * 4 + 0"))
    }
    pub fn load(&mut self, of: &str, at: &str) -> String {
        let p = self.place(of, at);
        self.line(format!("load.i32 {p} + 0 align 4"))
    }
    pub fn less(&mut self, a: &str, b: &str) {
        let fits = self.line(format!("cmp.ult {a}, {b}"));
        self.put(&format!("  check.bounds {fits}"));
    }
}

pub fn is_free(seed: u64) -> bool {
    seed % 2 == 0
}

fn chosen(t: &mut Text, r: &mut Rng, sum: &str) -> String {
    let (one, none) = (t.whole(1), t.whole(0));
    let first = r.below(5) as u32;
    let second = if r.chance(15) { first } else { r.below(5) as u32 };
    let (first, second) = (t.whole(first), t.whole(second));
    let mut all = [one.clone(), none.clone(), sum.to_string(), "v0".to_string()];
    let (yes, no, end) = (r.pick(&[0, 1, 2, 3]), r.pick(&[0, 1, 2, 3]), r.pick(&[0, 1, 2, 3]));
    let (a, b, c, d) = (t.block(), t.block(), t.block(), t.block());
    let is = |t: &mut Text, r: &mut Rng, k: &str, to: String, on: String| {
        let is_turned = r.chance(40);
        let of = if r.chance(20) { "v0" } else { sum };
        let how = if r.chance(20) { [("ule", "ugt"), ("uge", "ult")][r.below(2)] } else { ("eq", "ne") };
        let cond = t.line(format!("cmp.{} {of}, {k}", if is_turned { how.1 } else { how.0 }));
        t.put(&if is_turned { format!("  br {cond}, {on}, {to}") } else { format!("  br {cond}, {to}, {on}") });
    };
    let straight = r.chance(70);
    let to = if straight { format!("b{d}({})", all[yes]) } else { format!("b{c}") };
    is(t, r, &first, to, format!("b{a}"));
    t.put(&format!("b{a}:"));
    if r.chance(30) {
        all[2] = t.line(format!("xor {sum}, {one}"));
    }
    is(t, r, &second, format!("b{b}"), format!("b{d}({})", all[no]));
    t.put(&format!("b{b}:"));
    let x = t.load("v5", "v0");
    let last = if r.chance(50) {
        let is = t.line(format!("cmp.eq {x}, {one}"));
        t.line(format!("select {is}, {one}, {none}"))
    } else {
        t.line(format!("add {x}, {}", all[end]))
    };
    t.put(&format!("  jump b{d}({last})"));
    if !straight {
        t.put(&format!("b{c}:"));
        let more = t.line(format!("add {sum}, {one}"));
        t.put(&format!("  jump b{d}({more})"));
    }
    let v = t.block();
    t.put(&format!("b{d}(v{v}: i32):"));
    format!("v{v}")
}

pub fn generate(seed: u64) -> Kernel {
    let mut r = Rng::new(seed ^ 0x6c61_7374);
    let kind = if is_free(seed) { FREE } else { r.range(1, KINDS) as u32 };
    let runs = r.range(1, 6) as u32;
    let parts = r.range(2, 8) as u32;
    let mut t = Text { text: String::new(), next: 100 };
    let k = t.whole(parts);
    let first = t.line(format!("mul v0, {k}"));
    let mut all = vec![];
    for c in 0..parts {
        let more = t.whole(c);
        let at = t.line(format!("add {first}, {more}"));
        t.less(&at, "v8");
        all.push(t.load("v3", &at));
    }
    let part = all[r.below(all.len())].clone();
    let sum = all.iter().cloned().reduce(|a, b| t.line(format!("ck.uadd {a}, {b}"))).unwrap();
    let most = r.range(4, 9) as u32;
    let mut said = sum.clone();
    match kind {
        READS_WHERE_IT_SAYS => {
            t.less(&sum, "v9");
            said = t.load("v4", &sum);
        }
        READS_WHERE_A_PART_SAYS => {
            t.less(&sum, "v9");
            said = t.load("v4", &part);
        }
        WRITES_WHERE_A_PART_SAYS => {
            let k = t.whole(most);
            t.less(&sum, &k);
            let eight = t.whole(9);
            let from = t.line(format!("mul v0, {eight}"));
            let at = t.line(format!("add {from}, {part}"));
            let p = t.place("v2", &at);
            t.put(&format!("  store {sum}, {p} + 0 align 4"));
        }
        TURNS_AS_OFTEN => {
            let is_past = t.line(format!("cmp.ule {sum}, v9"));
            t.put(&format!("  check.bounds {is_past}"));
            let (none, one) = (t.whole(0), t.whole(1));
            let (head, body, out) = (t.block(), t.block(), t.block());
            let (i, held) = (t.block(), t.block());
            t.put(&format!("  jump b{head}({none}, {none})\nb{head}(v{i}: i32, v{held}: i32):"));
            let goes = t.line(format!("cmp.ult v{i}, {part}"));
            t.put(&format!("  br {goes}, b{body}, b{out}\nb{body}:"));
            let x = t.load("v4", &format!("v{i}"));
            let more = t.line(format!("add v{held}, {x}"));
            let next = t.line(format!("add v{i}, {one}"));
            t.put(&format!("  jump b{head}({next}, {more})\nb{out}:"));
            said = format!("v{held}");
        }
        ASKS_AGAIN => {
            let x = t.load("v5", "v0");
            t.less(&x, "v9");
            said = t.load("v4", &x);
        }
        CHOOSES_WHERE => {
            let k = t.whole(most);
            let fits = t.line(format!("cmp.ult {sum}, {k}"));
            t.put(&format!("  check.bounds {fits}"));
            let none = t.whole(0);
            let at = t.line(format!("select {fits}, {part}, {none}"));
            t.less(&k, "v9");
            said = t.load("v4", &at);
        }
        _ => {}
    }
    let mixed = if said == sum { sum.clone() } else { t.line(format!("xor {sum}, {said}")) };
    let result = if r.chance(65) { chosen(&mut t, &mut r, &mixed) } else { mixed };
    let nine = t.whole(9);
    let own = t.line(format!("mul v0, {nine}"));
    let eight = t.whole(8);
    let own = t.line(format!("add {own}, {eight}"));
    let own = t.place("v2", &own);
    if r.chance(20) {
        let (a, b) = (t.block(), t.block());
        let one = t.whole(1);
        let is = t.line(format!("cmp.ugt {result}, {one}"));
        t.put(&format!("  br {is}, b{a}, b{b}\nb{a}:\n  store {result}, {own} + 0 align 4\n  jump b{b}\nb{b}:"));
    } else {
        t.put(&format!("  store {result}, {own} + 0 align 4"));
    }
    let whole = format!(
        "func @shader(v0: i32, v1: ptr noalias nonnull, v2: ptr noalias nonnull align 4, v3: ptr noalias nonnull align 4, v4: ptr noalias nonnull align 4, v5: ptr noalias nonnull align 4) {{
b0:
  v6 = load.i32 v1 + 0 align 4
  v7 = cmp.ult v0, v6
  br v7, b1, b2
b1:
  v8 = load.i32 v1 + 8 align 4
  v9 = load.i32 v1 + 12 align 4
{}  jump b2
b2:
  ret
}}",
        t.text
    );
    let bad = r.pick(&[0, 0, 0, 12, 30]);
    let list: Vec<u32> = (0..runs * parts).map(|_| if r.chance(bad) { r.pick(&[u32::MAX, u32::MAX - 1, 1 << 31, 1 << 30, 3 << 30]) } else { r.below(3) as u32 }).collect();
    let short = r.pick(&[1usize, 3, 6, 16, 16]);
    let bytes = |all: &[u32]| all.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
    let table: Vec<u32> = (0..short).map(|_| r.below(5) as u32).collect();
    let far = r.pick(&[0, 0, 40]);
    let ones: Vec<u32> = (0..runs).map(|_| if r.chance(far) { 1000 } else { r.below(2) as u32 }).collect();
    let mut k = kernel(&whole, runs, 1, &[(Use::Own, 36, &vec![0; runs as usize * 36]), (Use::Read, 4, &bytes(&list)), (Use::Read, 4, &bytes(&table)), (Use::Read, 4, &bytes(&ones))], &[]);
    k.turns = false;
    k
}

pub fn reads_what_is_left(k: &Kernel, list: Vec<u8>) -> Kernel {
    let text = "func @shader(v0: i32, v1: ptr noalias nonnull, v2: ptr noalias nonnull align 4, v3: ptr noalias nonnull align 4, v4: ptr noalias nonnull align 4) {
b0:
  v6 = load.i32 v1 + 0 align 4
  v7 = cmp.ult v0, v6
  br v7, b1, b2
b1:
  v8 = load.i32 v1 + 8 align 4
  v9 = load.i32 v1 + 12 align 4
  v10 = iconst.i32 9
  v11 = mul v0, v10
  v12 = iconst.i32 8
  v13 = add v11, v12
  v14 = cmp.ult v13, v8
  check.bounds v14
  v15 = zext.i64 v13
  v16 = addr v3 + v15 * 4 + 0
  v17 = load.i32 v16 + 0 align 4
  v18 = cmp.ult v17, v9
  check.bounds v18
  v19 = zext.i64 v17
  v20 = addr v4 + v19 * 4 + 0
  v21 = load.i32 v20 + 0 align 4
  v22 = zext.i64 v0
  v23 = addr v2 + v22 * 4 + 0
  store v21, v23 + 0 align 4
  jump b2
b2:
  ret
}";
    let mut next = kernel(text, k.count, 1, &[(Use::Own, 4, &vec![0; k.count as usize * 4]), (Use::Read, 4, &list), (Use::Read, 4, &[7; 64])], &[]);
    next.turns = false;
    next
}
