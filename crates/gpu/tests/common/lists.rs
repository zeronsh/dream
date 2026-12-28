use super::functions::{Program, WORDS, kernel_of};
use dream_interp::rng::Rng;

const MOST: usize = 15;

struct Text {
    r: Rng,
    lines: Vec<String>,
    next: u32,
}

impl Text {
    fn line(&mut self, text: String) -> String {
        self.next += 1;
        self.lines.push(format!("  v{} = {text}", self.next));
        format!("v{}", self.next)
    }
    fn whole(&mut self, k: i64) -> String {
        self.line(format!("iconst.i32 {k}"))
    }
    fn put(&mut self, text: String) {
        self.lines.push(text);
    }
    fn element(&mut self, index: &str, words: usize, word: usize) -> String {
        let wide = self.line(format!("zext.i64 {index}"));
        let split = if self.r.chance(50) { word * 4 } else { 0 };
        let at = self.line(format!("addr v1 + {wide} * {} + {split}", words * 4));
        self.line(format!("load.i32 {at} + {} align 4", word * 4 - split))
    }
    fn mixed(&mut self, a: &str, b: &str) -> String {
        let op = self.r.pick(&["add", "xor", "sub", "mul", "umax"]);
        self.line(format!("{op} {a}, {b}"))
    }
}

pub fn generate(seed: u64) -> Program {
    let mut t = Text { r: Rng::new(seed), lines: vec![], next: 100 };
    let words = t.r.pick(&[1usize, 2, 4, 8]);
    let many = t.r.range(1, 32 / words.min(4));
    let all = words * many;
    let least = [1, 3, 7, MOST].into_iter().rfind(|k| *k <= all).unwrap();
    let odd = if t.r.chance(35) { t.r.range(1, 8) } else { 0 };
    let word = t.r.below(words);
    let start = if t.r.chance(25) { t.r.range(0, 2) } else { 0 };
    let index = {
        let at = t.line("zext.i64 v10".into());
        let at = t.line(format!("addr v1 + {at} * 4 + 0"));
        t.line(format!("load.i32 {at} align 4"))
    };
    let index = match t.r.below(5) {
        0 => {
            let k = t.whole(7);
            t.line(format!("and {index}, {k}"))
        }
        1 => {
            let k = t.whole(1);
            t.line(format!("add {index}, {k}"))
        }
        2 => {
            let k = t.whole(3);
            t.line(format!("umax {index}, {k}"))
        }
        _ => index,
    };
    let before = if t.r.chance(30) { t.mixed(&index, "v10") } else { "v11".into() };
    if odd == 1 {
        let k = t.whole(3);
        let other = t.line(format!("cmp.ne {before}, {k}"));
        t.put(format!("  check.assert {other}"));
    }
    if odd == 2 {
        t.put("  store v11, v0 + 8 align 4".into());
    }
    let len = if odd == 3 { t.line("load.i32 v2 + 4 align 4".into()) } else { "v4".into() };
    let is_within = t.line(format!("cmp.ult {index}, {len}"));
    t.put(format!("  check.bounds {is_within}"));
    if odd == 4 {
        let k = t.whole(5);
        let other = t.line(format!("cmp.ne {before}, {k}"));
        t.put(format!("  check.bounds {other}"));
    }
    let one = t.element(&index, words, word);
    let mut kept = t.mixed("v11", &one);
    for _ in 0..t.r.below(3) {
        let word = t.r.below(words);
        let more = match t.r.below(4) {
            0 => index.clone(),
            1 => before.clone(),
            _ => t.element(&index, words, word),
        };
        kept = t.mixed(&kept, &more);
    }
    if odd == 5 {
        let at = t.line("zext.i64 v10".into());
        let at = t.line(format!("addr v1 + {at} * 4 + 0"));
        let more = t.line(format!("load.i32 {at} align 4"));
        kept = t.mixed(&kept, &more);
    }
    if odd == 6 {
        let next = t.whole(1);
        let next = t.line(format!("lshr {index}, {next}"));
        let more = t.element(&next, words, word);
        kept = t.mixed(&kept, &more);
    }
    if t.r.chance(50) {
        let k = t.r.range(0, 9) as i64;
        let k = t.whole(k);
        let asked = if t.r.chance(50) { one.clone() } else { kept.clone() };
        let is = t.line(format!("cmp.ult {asked}, {k}"));
        if t.r.chance(50) {
            kept = t.line(format!("select {is}, {kept}, v11"));
        } else {
            t.put(format!("  br {is}, b4, b5(v11)\nb4:"));
            let mut more = kept.clone();
            for _ in 0..t.r.range(1, 5) {
                more = t.mixed(&more, &one);
            }
            t.put(format!("  jump b5({more})\nb5(v90: i32):"));
            kept = "v90".into();
        }
    }
    if odd == 7 {
        let k = t.whole(77);
        let is = t.line(format!("cmp.eq {kept}, {k}"));
        t.put(format!("  br {is}, b3({kept}), b6\nb6:"));
    }
    let guard = t.r.chance(50);
    let (question, ways) = t.r.pick(&[
        ("ult v5, v8", "b7, b3(v9)"),
        ("ult v5, v8", "b7, b3(v9)"),
        ("ugt v8, v5", "b7, b3(v9)"),
        ("uge v5, v8", "b3(v9), b7"),
        ("ne v8, v41", "b7, b3(v9)"),
        ("ne v4, v41", "b7, b3(v9)"),
        ("ult v5, v8", "b7, b3(v41)"),
    ]);
    let enters = if guard { format!("  v40 = cmp.{question}\n  br v40, {ways}\nb7:\n  jump b1(v5, v9)") } else { "  jump b1(v5, v9)".into() };
    let body = t.lines.join("\n");
    let text = format!(
        "
func @shader(v0: ptr noalias nonnull align 4, v1: ptr noalias readonly nonnull align 4, v2: ptr noalias nonnull deref 24 align 16) {{
b0:
  v3 = load.i32 v2 + 0 align 4
  v4 = load.i32 v2 + 4 align 4
  v5 = iconst.i32 {start}
  v6 = iconst.i32 1
  v7 = iconst.i32 {least}
  v8 = and v3, v7
  v9 = load.i32 v2 + 8 align 4
  v41 = iconst.i32 0
{enters}
b1(v10: i32, v11: i32):
  v12 = cmp.ult v10, v8
  br v12, b2, b3(v11)
b2:
{body}
  v91 = add v10, v6
  jump b1(v91, {kept})
b3(v92: i32):
  store v92, v0 + 0 align 4
  store v8, v0 + 4 align 4
  store v41, v0 + 8 align 4
  store v41, v0 + 12 align 4
  ret
}}
"
    );
    let r = &mut t.r;
    let given: Vec<[u32; WORDS]> = (0..12)
        .map(|k| {
            let len = match k {
                0 => 0,
                1..6 => many as u32,
                _ => r.range(0, many) as u32,
            };
            let turns = if r.chance(15) { r.range(0, 1) } else { r.range(0, MOST) };
            let (turns, len) = if k == 6 { (0, 0) } else { (turns as u32, len) };
            [turns, len, r.range(0, 9) as u32, 0, 0, 0]
        })
        .collect();
    let mut p = kernel_of(&text, &given);
    let high = r.pick(&[many, many, many + 1, many * 2]);
    p.cells = (0..all).flat_map(|_| (if r.chance(2) { u32::MAX - r.below(3) as u32 } else { r.below(high) as u32 }).to_le_bytes()).collect();
    p
}
