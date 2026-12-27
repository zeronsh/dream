use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::cfg::Cfg;
use dream_ir::entries::enter_loops_at_one_place;
use dream_ir::{Block, Module, Term, parse::parse_module, verify};

fn jumps_anywhere(r: &mut Rng) -> String {
    let most = [9, 40][r.below(8) / 7];
    let n = 3 + r.below(most);
    let extra: Vec<Vec<&str>> = (0..n).map(|_| (0..r.below(4)).map(|_| ["i32", "i64"][r.below(2)]).collect()).collect();
    let mut next = 1000;
    let mut name = || {
        next += 1;
        format!("v{next}")
    };
    let mut text = String::from("func @f(v0: i64, v1: i64) -> i64 export {\nb0:\n v2 = trunc.i32 v0\n");
    let to = |r: &mut Rng, sum: &str, fuel: &str, short: &str| {
        let k = r.below(n);
        let more: String = extra[k].iter().map(|ty| format!(", {}", if *ty == "i32" { short } else { sum })).collect();
        format!("b{}({sum}, {fuel}{more})", k + 1)
    };
    let (yes, no) = (to(r, "v0", "v1", "v2"), to(r, "v0", "v1", "v2"));
    text += &format!(" v3 = iconst.i64 0\n v4 = cmp.slt v0, v3\n br v4, {yes}, {no}\n");
    for (k, types) in extra.iter().enumerate() {
        let (sum, fuel) = (name(), name());
        let given: Vec<String> = types.iter().map(|_| name()).collect();
        let params: String = given.iter().zip(types).map(|(v, ty)| format!(", {v}: {ty}")).collect();
        text += &format!("b{}({sum}: i64, {fuel}: i64{params}):\n", k + 1);
        let mut now = sum;
        for (v, ty) in given.iter().zip(types) {
            let wide = if *ty == "i32" { name() } else { v.clone() };
            if *ty == "i32" {
                text += &format!(" {wide} = zext.i64 {v}\n");
            }
            let mixed = name();
            text += &format!(" {mixed} = xor {now}, {wide}\n");
            now = mixed;
        }
        let [factor, product, more, sum, one, left, none, over, short, five, bits] = std::array::from_fn(|_| name());
        text += &format!(" {factor} = iconst.i64 {}\n {product} = mul {now}, {factor}\n {more} = iconst.i64 {}\n {sum} = add {product}, {more}\n", 3 + 2 * r.below(1000), k + 1);
        text += &format!(" {one} = iconst.i64 1\n {left} = sub {fuel}, {one}\n {none} = iconst.i64 0\n {over} = cmp.sle {left}, {none}\n {short} = trunc.i32 {sum}\n");
        text += &format!(" {five} = iconst.i64 {}\n {bits} = and {sum}, {five}\n", [1, 4, 6, 12][r.below(4)]);
        let test = name();
        text += &format!(" br {over}, b{}({sum}), b{}\nb{}:\n", 100, 200 + k, 200 + k);
        let mut go = || to(r, &sum, &left, &short);
        text += &match k % 3 {
            0 => format!(" jump {}\n", go()),
            1 => format!(" {test} = cmp.eq {bits}, {none}\n br {test}, {}, {}\n", go(), go()),
            _ => format!(" switch {bits} [0: {}, 4: {}, else {}]\n", go(), go(), go()),
        };
    }
    text + "b100(v5: i64):\n ret v5\n}"
}

fn answers(m: &Module) -> Vec<Outcome> {
    let f = m.find("f").unwrap();
    (0..12).map(|k: u64| Machine::new(m).call(f, &[Val::i64(k.wrapping_mul(0x9e37_79b9_7f4a_7c15) as i64), Val::i64(1 + 9 * k as i64)])).collect()
}

#[test]
fn loops_that_are_entered_anywhere_do_the_same_from_one_place() {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(600);
    let mut changed = 0;
    for seed in 0..count {
        let text = jumps_anywhere(&mut Rng::new(seed));
        let mut m = parse_module(&text).unwrap_or_else(|e| panic!("{e:?}\n{text}"));
        let before = answers(&m);
        assert!(before.iter().all(|o| matches!(o, Outcome::Returned(_))), "{before:?}\n{text}");
        let f = m.find("f").unwrap();
        let size = |m: &Module| m.bodies[f].as_ref().unwrap().blocks.len();
        let small = size(&m);
        changed += enter_loops_at_one_place(m.bodies[f].as_mut().unwrap()) as u64;
        assert!(size(&m) < 6 * small, "{} of {small}\n{text}", size(&m));
        verify::module(&m).unwrap_or_else(|e| panic!("{e:?}\n{text}"));
        assert!(!Cfg::compute(m.bodies[f].as_ref().unwrap()).has_loops_with_several_entries(), "{text}");
        assert_eq!(format!("{before:?}"), format!("{:?}", answers(&m)), "{text}");
    }
    assert!(changed * 2 > count, "{changed}");
}

#[test]
fn a_loop_within_a_loop_that_is_entered_at_both_turns_without_the_others_gate() {
    let text = "func @f(v0: i64) -> i64 export {
b0:
 v1 = iconst.i64 1
 v2 = cmp.slt v0, v1
 br v2, b1(v0), b2(v0)
b1(v3: i64):
 v4 = add v3, v1
 jump b2(v4)
b2(v5: i64):
 v6 = mul v5, v5
 v7 = cmp.slt v6, v0
 br v7, b2(v6), b3
b3:
 v8 = cmp.eq v6, v1
 br v8, b1(v6), b4
b4:
 ret v6
}";
    let mut m = parse_module(text).unwrap();
    let id = m.find("f").unwrap();
    let f = m.bodies[id].as_mut().unwrap();
    assert!(enter_loops_at_one_place(f));
    let Term::Br { then, .. } = f.blocks[Block(2)].term else { panic!() };
    assert_eq!(then.block, Block(2));
}
