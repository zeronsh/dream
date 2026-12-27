use super::functions::{Program, WORDS, kernel_of};
use dream_interp::fuzz::Case;
use dream_interp::rng::Rng;
use dream_ir::FuncId;
use dream_ir::parse::parse_module;
use std::fmt::Write as _;

const KEPT_FOR_THE_NEXT_TURN: &str = "
func @shader(v0: ptr noalias nonnull align 4, v1: ptr noalias readonly nonnull align 4, v2: ptr noalias nonnull deref 24 align 16) {
b0:
  v3 = load.i32 v2 + 0 align 4
  v4 = load.i32 v2 + 4 align 4
  v5 = iconst.i32 0
  v6 = iconst.i32 1
  v7 = load.i32 v2 + 8 align 4
  v8 = iconst.i32 63
  v9 = iconst.i32 5
  v14 = and v4, v8
  jump b1(v5, v14, v5)
b1(v10: i32, v11: i32, v12: i32):
  v13 = cmp.ult v10, v3
  br v13, b2(v5, v12), b7
b2(v20: i32, v21: i32):
  v22 = add v11, v20
  v23 = and v22, v8
  v24 = zext.i64 v23
  v25 = addr v1 + v24 * 4 + 0
  v26 = load.i32 v25 + 0 align 4
  v27 = add v21, v26
  v28 = and v27, v6
  v29 = cmp.ne v28, v5
  br v29, b3, b4(v11)
b3:
  store v27, v0 + 8 align 4
  v30 = mul v27, v9
  jump b4(v30)
b4(v31: i32):
  v32 = xor v27, v31
  v33 = add v20, v6
  v34 = cmp.ult v33, v7
  br v34, b2(v33, v32), b5
BEHINDb7:
  store v12, v0 + 0 align 4
  store v11, v0 + 4 align 4
  ret
}
";

const READ_BEHIND: [&str; 2] = [
    "b5:
  v35 = add v32, v10
  v36 = add v10, v6
  jump b1(v36, v35, v32)
",
    "b5:
  v39 = zext.i64 v11
  v40 = addr v1 + v39 * 4 + 0
  v35 = and v32, v6
  v36 = cmp.ne v35, v5
  br v36, b6, b8(v11)
b6:
  store v32, v0 + 12 align 4
  v37 = mul v32, v9
  jump b8(v37)
b8(v38: i32):
  v41 = load.i32 v40 + 0 align 4
  v42 = add v38, v41
  v43 = and v42, v8
  v44 = add v10, v6
  jump b1(v44, v43, v32)
",
];

pub fn read_behind(seed: u64) -> Program {
    let given: [[u32; WORDS]; 12] = std::array::from_fn(|k| [k as u32 % 5, k as u32 * 7, 9 - k as u32 / 2, 0, 0, 0]);
    let mut p = kernel_of(&KEPT_FOR_THE_NEXT_TURN.replace("BEHIND", READ_BEHIND[seed as usize % 2]), &given);
    p.cells = (0..64u32).flat_map(|k| (k * k % 23).to_le_bytes()).collect();
    p
}

struct Text {
    r: Rng,
    text: String,
    next: u32,
    blocks: u32,
    carried: Vec<String>,
}

impl Text {
    fn line(&mut self, op: String) -> String {
        self.next += 1;
        _ = writeln!(self.text, "  v{} = {op}", self.next);
        format!("v{}", self.next)
    }
    fn block(&mut self) -> u32 {
        self.blocks += 1;
        self.blocks
    }
    fn loaded(&mut self, from: &str) -> String {
        let place = self.line(format!("and {from}, v8"));
        let wide = self.line(format!("zext.i64 {place}"));
        let at = self.line(format!("addr v0 + {wide} * 4 + 256"));
        self.line(format!("load.i32 {at} + 0 align 4"))
    }
    fn one_of(&mut self, all: &[String]) -> String {
        all[self.r.below(all.len())].clone()
    }
    fn is_odd(&mut self, x: &str) -> String {
        let mask = self.r.pick(&["v6", "v9", "v9"]);
        let low = self.line(format!("and {x}, {mask}"));
        self.line(format!("cmp.eq {low}, v5"))
    }
    fn given_on(&mut self, seen: &[String]) -> Vec<String> {
        let own = self.carried.clone();
        own.iter()
            .map(|c| match self.r.range(0, 9) {
                0..=4 => c.clone(),
                5 | 6 => self.one_of(seen),
                7 => self.one_of(&own),
                _ => {
                    let (x, y) = (self.one_of(seen), self.one_of(&own));
                    self.line(format!("add {x}, {y}"))
                }
            })
            .collect()
    }
    fn turn(&mut self, turn: &str, back: u32, out: u32, seen: &mut Vec<String>, depth: usize) {
        if self.r.chance(60) {
            let from = if self.r.chance(50) { self.one_of(&self.carried.clone()) } else { self.one_of(seen) };
            let x = self.loaded(&from);
            seen.push(x);
        }
        if depth > 0 && self.r.chance(75) {
            let asked = self.one_of(seen);
            let cond = self.is_odd(&asked);
            let (yes, no) = (self.block(), self.block());
            _ = writeln!(self.text, "  br {cond}, b{yes}, b{no}");
            for b in [yes, no] {
                _ = writeln!(self.text, "b{b}:");
                self.turn(turn, back, out, &mut seen.clone(), depth - 1);
            }
            return;
        }
        if depth > 0 && self.r.chance(35) {
            let (head, body, more, same, behind) = (self.block(), self.block(), self.block(), self.block(), self.block());
            let first = self.one_of(&self.carried.clone());
            self.next += 2;
            let (k, own) = (format!("v{}", self.next - 1), format!("v{}", self.next));
            _ = writeln!(self.text, "  jump b{head}(v5, {first})\nb{head}({k}: i32, {own}: i32):");
            let goes = self.line(format!("cmp.ult {k}, v9"));
            _ = writeln!(self.text, "  br {goes}, b{body}, b{behind}\nb{body}:");
            let from = self.line(format!("add {k}, {turn}"));
            let x = self.loaded(&from);
            let next = self.line(format!("add {k}, v6"));
            let cond = self.is_odd(&x);
            _ = writeln!(self.text, "  br {cond}, b{more}, b{same}\nb{more}:\n  jump b{head}({next}, {x})\nb{same}:\n  jump b{head}({next}, {own})\nb{behind}:");
            seen.push(own);
        }
        let all = self.given_on(seen);
        if self.r.chance(12) {
            _ = writeln!(self.text, "  jump b{out}({})", all.join(", "));
            return;
        }
        let next = self.line(format!("add {turn}, v6"));
        _ = writeln!(self.text, "  jump b{back}({next}, {})", all.join(", "));
    }
}

pub const GIVEN_ITSELF: &str = "
func @main(v0: ptr) -> i64 export {
b0:
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  v3 = iconst.i32 7
  jump b1(v1, v1, v1)
b1(v4: i32, v5: i32, v6: i32):
  v7 = cmp.ult v4, v3
  br v7, b2, b5
b2:
  v8 = add v4, v2
  v9 = zext.i64 v4
  v10 = addr v0 + v9 * 4 + 0
  v11 = load.i32 v10 + 0 align 4
  v12 = and v4, v2
  v13 = cmp.eq v12, v1
  br v13, b3, b4
b3:
  store v4, v0 + 72 align 4
  jump b1(v8, v11, v6)
b4:
  store v4, v0 + 76 align 4
  jump b1(v8, v5, v11)
b5:
  store v5, v0 + 64 align 4
  store v6, v0 + 68 align 4
  v14 = iconst.i64 0
  ret v14
}
";

pub fn carried(seed: u64) -> Case {
    let mut r = Rng::new(seed);
    let many = r.range(1, 5);
    let names: Vec<String> = (0..many).map(|k| format!("v{}", 20 + k)).collect();
    let params = |from: usize| (0..many).map(|k| format!("v{}: i32", from + k)).collect::<Vec<_>>().join(", ");
    let mut t = Text { r, text: String::new(), next: 100, blocks: 10, carried: names.clone() };
    let mut seen = vec!["v10".to_string()];
    let depth = t.r.range(1, 3);
    t.turn("v10", 1, 3, &mut seen, depth);
    let firsts: Vec<&str> = (0..many).map(|_| t.r.pick(&["v3", "v4", "v5", "v6"])).collect();
    let mut told = String::new();
    for k in 0..many {
        _ = writeln!(told, "  store v{}, v0 + {} align 4", 30 + k, 512 + k * 4);
    }
    let text = format!(
        "
func @main(v0: ptr) -> i64 export {{
b0:
  v3 = load.i32 v0 + 0 align 4
  v4 = load.i32 v0 + 4 align 4
  v5 = iconst.i32 0
  v6 = iconst.i32 1
  v7 = load.i32 v0 + 8 align 4
  v8 = iconst.i32 63
  v9 = iconst.i32 3
  v11 = and v7, v8
  jump b1(v5, {})
b1(v10: i32, {}):
  v12 = cmp.ult v10, v11
  br v12, b2, b4
b2:
{}b4:
  jump b3({})
b3({}):
{told}  v13 = iconst.i64 0
  ret v13
}}
",
        firsts.join(", "),
        params(20),
        t.text,
        names.join(", "),
        params(30),
    );
    let mut mem: Vec<u8> = (0..256u32).flat_map(|k| (k.wrapping_mul(seed as u32 | 1).wrapping_mul(2654435761) >> 9).to_le_bytes()).collect();
    mem[8] = seed as u8 % 24;
    Case { module: parse_module(&text).unwrap(), entry: FuncId(0), mem }
}
