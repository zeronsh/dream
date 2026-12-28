use super::slices::{Kernel, Use, kernel};
use dream_interp::rng::Rng;

struct Text {
    r: Rng,
    text: String,
    next: u32,
}

impl Text {
    fn line(&mut self, text: String) -> String {
        self.next += 1;
        self.text += &format!("  v{} = {text}\n", self.next);
        format!("v{}", self.next)
    }
    fn whole(&mut self, k: u32) -> String {
        self.line(format!("iconst.i32 {}", k as i32))
    }
    fn put(&mut self, text: &str) {
        self.text += text;
        self.text += "\n";
    }
    fn both(&mut self, all: Vec<String>) -> String {
        all.into_iter().reduce(|a, b| self.line(format!("and {a}, {b}"))).unwrap()
    }
    fn not(&mut self, v: &str) -> String {
        if self.r.chance(50) {
            return self.line(format!("not {v}"));
        }
        let one = self.line("iconst.b1 1".into());
        self.line(format!("xor {v}, {one}"))
    }
}

const ANY_PRODUCT: u32 = 1;
const LATE_LIMIT: u32 = 2;
const ANY_SUM: u32 = 3;
const OTHER_LENGTH: u32 = 4;
const UP_TO_THE_LENGTH: u32 = 5;
const LESS_THAN_THE_LAST: u32 = 6;
const OTHER_TIMES: u32 = 7;
const EITHER: u32 = 8;
const MORE_THAN_ONE_LESS: u32 = 9;
const MAY_BE_PAST: u32 = 10;
const TURNED: u32 = 11;
const NOTHING: u32 = 12;

pub fn generate(seed: u64) -> Kernel {
    let mut t = Text { r: Rng::new(seed ^ 0x636f_726e), text: String::new(), next: 100 };
    let wrong = if t.r.chance(35) { NOTHING } else { t.r.range(1, NOTHING as usize) as u32 };
    let is = |k: u32| wrong == k;
    let runs = t.r.range(2, 7) as u32;
    let times = if is(OTHER_TIMES) || is(ANY_PRODUCT) || is(LATE_LIMIT) { t.r.pick(&[2u32, 3, 3, 4, 5]) } else if is(LESS_THAN_THE_LAST) { t.r.pick(&[1u32, 1, 2, 3]) } else { t.r.pick(&[1u32, 2, 3, 3, 3, 4, 5]) };
    let reads = if is(LESS_THAN_THE_LAST) { t.r.range(2, 5) } else { t.r.range(1, 5) } as u32;
    let last = if is(LESS_THAN_THE_LAST) { reads - 2 } else { reads - 1 };
    let needed = (runs - 1) * times + reads;
    let is_short = t.r.chance(if is(NOTHING) { 30 } else { 70 });
    let len = if is_short { needed.saturating_sub(t.r.range(1, 4) as u32) } else { needed + t.r.below(3) as u32 };
    let places = t.r.range(1, 12) as u32;
    let others = if is(OTHER_LENGTH) { needed + 3 } else { t.r.pick(&[len, len + 1, places, 40]) };
    let around = (u32::MAX / times).wrapping_add(1);
    let is_own = !(is(ANY_PRODUCT) || is(LATE_LIMIT) || is(ANY_SUM) || is(MAY_BE_PAST)) && t.r.chance(60);
    let end = if is(ANY_PRODUCT) || is(LATE_LIMIT) {
        around.wrapping_add(1)
    } else if is(ANY_SUM) {
        (u32::MAX / times).wrapping_add(1)
    } else if is(MAY_BE_PAST) {
        1
    } else {
        t.r.pick(&[runs, runs + 1])
    };
    let whole = "v0: i32, v1: ptr noalias nonnull, v2: ptr noalias nonnull align 4, v3: ptr noalias nonnull align 4, v4: ptr noalias nonnull align 4, v5: ptr noalias nonnull align 4";
    t.text = format!("func @shader({whole}) {{\nb0:\n  v6 = load.i32 v1 + 0 align 4\n  v7 = cmp.ult v0, v6\n  br v7, b1, b99\nb1:\n  v8 = load.i32 v1 + 8 align 4\n  v9 = load.i32 v1 + 12 align 4\n  v10 = load.i32 v1 + 16 align 4\n  v11 = load.i32 v1 + 20 align 4\n");
    let k = t.whole(times);
    let end_of = if is_own { "v6" } else { "v11" };
    let mut all = vec![];
    if !is_own && !is(MAY_BE_PAST) {
        all.push(t.line(format!("cmp.ult v0, {end_of}")));
    }
    let most = if is(NOTHING) && t.r.chance(25) {
        "v0".into()
    } else {
        let minus = t.whole(if is(MORE_THAN_ONE_LESS) { u32::MAX - 1 } else { u32::MAX });
        t.line(format!("add {end_of}, {minus}"))
    };
    if !is(ANY_PRODUCT) {
        let limit = t.whole(u32::MAX / times + is(LATE_LIMIT) as u32);
        let is_past = t.line(format!("cmp.ugt {most}, {limit}"));
        all.push(t.not(&is_past));
    }
    let by = if is(OTHER_TIMES) { t.whole(times - 1) } else { k.clone() };
    let first = t.line(format!("mul {most}, {by}"));
    let more = t.whole(last);
    let asked = t.line(format!("add {first}, {more}"));
    if !is(ANY_SUM) {
        let is_past = t.line(format!("cmp.ult {asked}, {first}"));
        all.push(t.not(&is_past));
    }
    let of = if is(OTHER_LENGTH) { "v10" } else { "v8" };
    let how = if is(UP_TO_THE_LENGTH) { "ule" } else { "ult" };
    all.push(t.line(format!("cmp.{how} {asked}, {of}")));
    let all = if is(EITHER) { all.into_iter().reduce(|a, b| t.line(format!("or {a}, {b}"))).unwrap() } else { t.both(all) };
    let is_denied = t.r.chance(40);
    let all = if is_denied { t.not(&all) } else { all };
    t.put(&if is(TURNED) != is_denied { format!("  br {all}, b80, b2\nb2:") } else { format!("  br {all}, b2, b80\nb2:") });
    let first = t.line(format!("mul v0, {k}"));
    let with = if t.r.chance(60) { most } else { "v11".into() };
    let mut sum = t.line(format!("add v0, {with}"));
    for c in 0..reads {
        let more = t.whole(c);
        let at = t.line(format!("add {first}, {more}"));
        if !is(NOTHING) || t.r.chance(30) {
            let fits = t.line(format!("cmp.ult {at}, v8"));
            t.put(&format!("  check.bounds {fits}"));
        }
        let index = if t.r.chance(60) {
            let wide = t.line(format!("zext.i64 {at}"));
            t.line(format!("addr v3 + {wide} * 4 + 0"))
        } else {
            let wide = t.line("zext.i64 v0".into());
            t.line(format!("addr v3 + {wide} * {} + {}", times * 4, c * 4))
        };
        let place = t.line(format!("load.i32 {index} + 0 align 4"));
        let fits = t.line(format!("cmp.ult {place}, v9"));
        t.put(&format!("  check.bounds {fits}"));
        let wide = t.line(format!("zext.i64 {place}"));
        let at = t.line(format!("addr v4 + {wide} * 8 + 0"));
        let part = t.r.pick(&[0, 4]);
        let x = t.line(format!("load.i32 {at} + {part} align 4"));
        let op = t.r.pick(&["add", "xor", "sub", "umax"]);
        sum = t.line(format!("{op} {sum}, {x}"));
        if t.r.chance(10) {
            let own = t.line("zext.i64 v0".into());
            let own = t.line(format!("addr v2 + {own} * 8 + 0"));
            t.put(&format!("  store {sum}, {own} + 4 align 4"));
        }
    }
    let own = "  v90 = zext.i64 v0\n  v91 = addr v2 + v90 * 8 + 0\n";
    t.put(&format!("{own}  store {sum}, v91 + 0 align 4\n  jump b99\nb80:"));
    let own = own.replace("v9", "v8");
    t.put(&format!("{own}  store v6, v81 + 4 align 4\n  jump b99\nb99:\n  ret\n}}"));
    let bad = t.r.pick(&[0, 0, 0, 0, 10, 40]);
    let list: Vec<u32> = (0..len).map(|_| if t.r.chance(bad) { places + t.r.below(3) as u32 } else { t.r.below(places as usize) as u32 }).collect();
    let bytes = |all: &[u32]| all.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
    let mut random = |n: u32| bytes(&(0..n).map(|_| t.r.next() as u32).collect::<Vec<_>>());
    let (one, two) = (random(places * 2), random(others));
    let mut k = kernel(&t.text, runs, 1, &[(Use::Own, 8, &vec![0; runs as usize * 8]), (Use::Read, 4, &bytes(&list)), (Use::Read, 8, &one), (Use::Read, 4, &two)], &[end]);
    k.turns = false;
    k
}
