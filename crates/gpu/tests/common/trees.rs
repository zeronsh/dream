use super::functions::{Program, WORDS, kernel_of};
use dream_interp::rng::Rng;

const CELLS: usize = 64;

struct Text {
    r: Rng,
    lines: Vec<String>,
    next: u32,
    words: usize,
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
    fn element(&mut self, wide: &str, past: usize, word: usize) -> String {
        let disp = (past * self.words + word) * 4;
        let split = if self.r.chance(50) { disp } else { 0 };
        let at = self.line(format!("addr v1 + {wide} * {} + {split}", self.words * 4));
        self.line(format!("load.i32 {at} + {} align 4", disp - split))
    }
    fn mixed(&mut self, a: &str, b: &str) -> String {
        let op = self.r.pick(&["add", "xor", "sub", "mul", "umax", "umin"]);
        self.line(format!("{op} {a}, {b}"))
    }
    fn asked(&mut self, a: &str, b: &str) -> String {
        let bits = self.r.pick(&[1i64, 1, 3]);
        let (sum, bits) = (self.mixed(a, b), self.whole(bits));
        let low = self.line(format!("and {sum}, {bits}"));
        self.line(format!("cmp.ne {low}, v41"))
    }
    fn is_below(&mut self, wide: &str) {
        let is = self.line(format!("cmp.ult {wide}, v42"));
        self.put(format!("  check.bounds {is}"));
    }
    fn held(&mut self, index: &str, past: i32) -> String {
        let (base, wide) = (self.line("slotaddr s0+0".into()), self.line(format!("zext.i64 {index}")));
        self.line(format!("addr {base} + {wide} * 4 + {}", past * 4))
    }
}

pub fn generate(seed: u64) -> Program {
    let mut t = Text { r: Rng::new(seed), lines: vec![], next: 100, words: 2 };
    t.words = t.r.pick(&[2usize, 4, 8]);
    let odd = if t.r.chance(45) { t.r.range(1, 14) } else { 0 };
    let most = (CELLS / t.words).min(16);
    let many = if odd == 3 { most } else { t.r.range(1, most) };
    let room = if odd == 3 { 2 } else { t.r.pick(&[1usize, 2, 3, 4, 4, 5, 8]) };
    let pair = t.r.chance(80);

    t.put("b2:".into());
    let mut best = t.mixed("v10", "v12");
    if t.r.chance(50) {
        if t.r.chance(15) {
            let had = t.line("load.i32 v0 + 12 align 4".into());
            let now = t.line(format!("add {had}, v43"));
            t.put(format!("  store {now}, v0 + 12 align 4"));
        }
        let turns = if t.r.chance(50) {
            "v13".into()
        } else {
            let k = t.whole(3);
            t.line(format!("and v13, {k}"))
        };
        t.put(format!("  jump b20(v41, {best})\nb20(v50: i32, v51: i32):"));
        let next = t.line("add v50, v43".into());
        let skips = t.r.chance(35);
        if skips {
            let low = t.line("and v50, v43".into());
            let is = t.line(format!("cmp.eq {low}, v41"));
            t.put(format!("  br {is}, b24, b25(v51)\nb24:"));
        }
        let (wide, base) = (t.line("zext.i64 v12".into()), t.line("zext.i64 v50".into()));
        let place = if t.r.chance(50) {
            let sum = t.line("ck.uadd v12, v50".into());
            t.line(format!("zext.i64 {sum}"))
        } else {
            t.line(format!("add {wide}, {base}"))
        };
        if t.r.chance(70) {
            t.is_below(&place);
        } else {
            let other = t.whole(((many * t.words) as i64 + 1) / 2 - 1);
            let low = t.line(format!("umin v50, {other}"));
            t.put(format!("  v52 = zext.i64 {low}"));
        }
        let place = if t.lines.last().unwrap().contains("v52") { "v52".into() } else { place };
        let one = if place == "v52" { let at = t.line("addr v1 + v52 * 4 + 0".into()); t.line(format!("load.i32 {at} align 4")) } else { t.element(&place, 0, 0) };
        let mut more = t.mixed("v51", &one);
        if skips {
            t.put(format!("  jump b25({more})\nb25(v56: i32):"));
            more = "v56".into();
        }
        if t.r.chance(30) {
            let k = t.whole(3);
            let low = t.line(format!("and {more}, {k}"));
            let is = t.line(format!("cmp.eq {low}, v41"));
            t.put(format!("  br {is}, b21({more}), b26\nb26:"));
        }
        t.put(format!("  v53 = cmp.ult {next}, {turns}\n  br v53, b20({next}, {more}), b21({more})\nb21(v57: i32):"));
        best = "v57".into();
    }
    if odd == 1 {
        t.put(format!("  store {best}, v0 + 8 align 4"));
    }
    t.put(format!("  jump b8({best})"));

    t.put("b3:".into());
    let first = match odd {
        2 => {
            let k = t.whole(1);
            t.line(format!("xor v12, {k}"))
        }
        _ => "v12".into(),
    };
    if odd == 4 {
        let k = t.whole(5);
        let is = t.line(format!("cmp.ne {first}, {k}"));
        t.put(format!("  check.assert {is}"));
    }
    let wide = t.line(format!("zext.i64 {first}"));
    t.is_below(&wide);
    let second = if pair {
        let one = t.line("iconst.i64 1".into());
        let next = t.line(format!("add {wide}, {one}"));
        t.is_below(&next);
        t.line(format!("trunc.i32 {next}"))
    } else {
        first.clone()
    };
    let (a, b) = (t.element(&wide, 0, 0), t.element(&wide, 0, 1));
    let past = pair as usize;
    let (c, d) = (t.element(&wide, past, 0), t.element(&wide, past, 1));
    if odd == 5 {
        let k = t.line("iconst.i64 1".into());
        let half = t.line(format!("lshr {wide}, {k}"));
        let more = t.element(&half, 0, 1);
        best = t.mixed("v10", &more);
    } else if odd == 6 {
        best = t.mixed("v10", "v11");
    } else {
        best = "v10".into();
    }
    let calm = if t.r.chance(30) { t.mixed(&best, &a) } else { best.clone() };
    let near = t.asked(&a, &c);
    let which = t.asked(&b, &d);
    if odd == 7 {
        let k = t.whole(6);
        let is = t.line(format!("cmp.eq {a}, {k}"));
        t.put(format!("  br {is}, b10({calm}), b22\nb22:"));
    }
    let is_turned = t.r.chance(30);
    t.put(if is_turned { format!("  br {near}, b7, b4\nb4:") } else { format!("  br {near}, b4, b7\nb4:") });
    let both = t.asked(&a, "v12");
    t.put(format!("  br {both}, b5, b6(v11)\nb5:"));
    let kept = if odd == 8 {
        let k = t.whole(1);
        t.line(format!("add {second}, {k}"))
    } else {
        t.line(format!("select {which}, {second}, {first}"))
    };
    let mut held = "v11".to_string();
    for k in 0..if odd == 9 { 2 } else { 1 } {
        if k == 0 || t.r.chance(50) {
            let is = t.line(format!("cmp.ult {held}, v44"));
            t.put(format!("  check.bounds {is}"));
        } else {
            let is = t.line(format!("cmp.ule v44, {held}"));
            t.put(format!("  br {is}, b6({held}), b23\nb23:"));
        }
        let at = t.held(&held, 0);
        t.put(format!("  store {kept}, {at} + 0 align 4"));
        held = t.line(format!("add {held}, v43"));
    }
    t.put(format!("  jump b6({held})\nb6(v54: i32):"));
    let (x, y) = (t.line(format!("select {which}, {a}, {c}")), t.line(format!("select {which}, {b}, {d}")));
    t.put(format!("  jump b1({calm}, v54, {x}, {y})\nb7:\n  jump b8({calm})\nb8(v55: i32):"));
    if odd == 10 {
        let k = t.whole(9);
        let is = t.line(format!("cmp.ne v55, {k}"));
        t.put(format!("  check.assert {is}"));
    }
    let is_nothing = if odd == 11 { t.line("cmp.ult v11, v43".into()) } else { t.line("cmp.eq v11, v41".into()) };
    t.put(format!("  br {is_nothing}, b10(v55), b9\nb9:"));
    let down = t.whole(-1);
    let left = t.line(format!("add v11, {down}"));
    if odd == 14 {
        let is = t.line(format!("cmp.ult {left}, v44"));
        t.put(format!("  check.bounds {is}"));
    }
    let at = if t.r.chance(50) { t.held("v11", -1) } else { t.held(&left, 0) };
    let popped = t.line(format!("load.i32 {at} + 0 align 4"));
    let wide = t.line(format!("zext.i64 {popped}"));
    t.is_below(&wide);
    let (x, y) = (t.element(&wide, 0, 0), t.element(&wide, 0, 1));
    let kept = if odd == 12 { t.mixed("v55", "v11") } else { "v55".into() };
    t.put(format!("  jump b1({kept}, {left}, {x}, {y})"));

    let turns = if t.r.chance(40) { t.r.range(1, 3) } else { 0 };
    let last = if turns > 0 {
        t.put("b10(v92: i32):".into());
        let mut x = t.mixed("v92", "v11");
        for k in 0..t.r.pick(&[4usize, 30, 70]) {
            let by = t.r.pick(&["v92", "v11", "v12", "v13", "v94"]);
            x = if k % 9 == 2 {
                let other = t.mixed(&x, by);
                t.line(format!("select v14, {x}, {other}"))
            } else {
                t.mixed(&x, by)
            };
        }
        let (next, all) = (t.line("add v94, v43".into()), t.whole(turns as i64));
        let is = t.line(format!("cmp.ule {next}, {all}"));
        t.put(format!("  br {is}, b60({x}, {next}), b61\nb61:"));
        x
    } else {
        t.put("b10(v92: i32):".into());
        "v92".into()
    };
    let body = t.lines.join("\n");
    let bytes = room * 4;
    let root = if odd == 13 {
        "  v47 = load.i32 v2 + 8 align 4\n  v48 = load.i32 v2 + 12 align 4"
    } else {
        "  v45 = iconst.i64 0\n  v46 = cmp.ult v45, v42\n  check.bounds v46\n  v47 = load.i32 v1 + 0 align 4\n  v48 = load.i32 v1 + 4 align 4"
    };
    let early = if odd == 3 { "  v15 = and v12, v43\n  v16 = zext.i64 v15\n  v17 = addr v0 + v16 * 4 + 8\n  v18 = load.i32 v17 + 0 align 4\n  v19 = add v18, v43\n  store v19, v17 + 0 align 4\n" } else { "" };
    let start = if odd == 14 { "v49" } else { "v41" };
    let (enter, best) = if turns > 0 { ("  jump b60(v3, v41)\nb60(v93: i32, v94: i32):\n", "v93") } else { ("", "v3") };
    let text = format!(
        "
func @shader(v0: ptr noalias nonnull align 4, v1: ptr noalias readonly nonnull align 4, v2: ptr noalias nonnull deref 24 align 16) {{
  slot s0 {bytes} align 4
b0:
  v3 = load.i32 v2 + 0 align 4
  v4 = load.i32 v2 + 4 align 4
  v41 = iconst.i32 0
  v42 = zext.i64 v4
  v43 = iconst.i32 1
  v44 = iconst.i32 {room}
{root}
  v49 = load.i32 v2 + 16 align 4
{enter}  jump b1({best}, {start}, v47, v48)
b1(v10: i32, v11: i32, v12: i32, v13: i32):
{early}  v14 = cmp.ne v13, v41
  br v14, b2, b3
{body}
  store {last}, v0 + 0 align 4
  store v11, v0 + 4 align 4
  ret
}}
"
    );
    let words = t.words;
    let r = &mut t.r;
    let given: Vec<[u32; WORDS]> = (0..12)
        .map(|k| {
            let len = match k {
                0 => 0,
                1 => 1,
                2..8 => many,
                _ => r.range(0, many),
            };
            [r.range(0, 9) as u32, len as u32, r.below(3) as u32, r.below(2) as u32, if odd == 14 && r.chance(70) { (room + 1 + r.below(20)) as u32 } else { 0 }, 0]
        })
        .collect();
    let mut p = kernel_of(&text, &given);
    let leaves = if odd == 3 { 8 } else { r.pick(&[20usize, 40, 60]) };
    let wild = if odd == 3 { 0 } else if odd == 5 { 15 } else { r.pick(&[0usize, 0, 2, 6]) };
    let mut cells = vec![0u32; CELLS];
    for k in 0..many {
        let next = k + 1 + r.below(2);
        cells[k * words] = if r.chance(wild) { r.pick(&[u32::MAX, u32::MAX - 1, many as u32, many as u32 + 3, 1 << 31]) } else { next as u32 };
        cells[k * words + 1] = if r.chance(leaves) || next + 1 >= many && !r.chance(wild) { r.range(1, 9) as u32 } else { 0 };
        for w in 2..words {
            cells[k * words + w] = r.below(99) as u32;
        }
    }
    cells.truncate(if odd == 13 && r.chance(50) { 0 } else { many * words });
    if cells.is_empty() {
        p.given.iter_mut().for_each(|g| g[4..8].fill(0));
    }
    p.cells = cells.into_iter().flat_map(u32::to_le_bytes).collect();
    p
}
