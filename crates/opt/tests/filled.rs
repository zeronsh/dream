use dream_ir::parse::parse_module;
use dream_opt::filled::Filled;

fn body(insts: &str) -> Filled {
    let m = parse_module(&format!("func @f(v0: i32, v1: ptr) -> i64 export {{\n slot s0 12 align 4\nb0:\n v2 = slotaddr s0+0\n v3 = iconst.i64 12\n{insts}\n}}\n")).unwrap();
    Filled::of(m.bodies[m.find("f").unwrap()].as_ref().unwrap())
}

const PARTS: &str = " store v0, v2 + 0 align 4\n store v0, v2 + 4 align 4\n store v0, v2 + 8 align 4\n";

#[test]
fn a_load_whose_store_is_gone_is_seen() {
    let whole = body(&format!("{PARTS} v4 = load.i64 v2 + 0 align 4\n ret v4"));
    let lost = body(" store v0, v2 + 0 align 4\n store v0, v2 + 8 align 4\n v4 = load.i64 v2 + 0 align 4\n ret v4");
    assert_eq!(whole.is_lost_in(&lost).map(|x| (x.0.0, x.1)), Some((0, 4)));
    assert!(whole.is_lost_in(&whole).is_none());
}

#[test]
fn what_nobody_reads_or_others_may_write_may_go() {
    let whole = body(&format!("{PARTS} v4 = load.i64 v2 + 0 align 4\n ret v4"));
    for after in [
        " store v0, v2 + 0 align 4\n ret v3",
        " store v0, v2 + 0 align 4\n v4 = load.i64 v2 + 0 align 4 ahead\n ret v4",
        " store v0, v2 + 0 align 4\n v4 = load.i64 v2 + 0 align 4\n ret v3",
        " memcopy v2, v1, v3 align 4\n v4 = load.i64 v2 + 0 align 4\n ret v4",
        " store v2, v1 + 0 align 4\n v4 = load.i64 v2 + 0 align 4\n ret v4",
        " v4 = addr v2 + v3 * 1 + 0\n store v0, v4 + 0 align 4\n v5 = load.i64 v2 + 0 align 4\n ret v5",
    ] {
        assert!(whole.is_lost_in(&body(after)).is_none(), "{after}");
    }
    let one_way = |other: &str| body(&format!(" store v0, v2 + 0 align 4\n v5 = cmp.eq v0, v0\n br v5, b1, b2\nb1:\n store v0, v2 + 4 align 4\n jump b3\nb2:\n{other} jump b3\nb3:\n v4 = load.i64 v2 + 0 align 4\n ret v4"));
    let copied = body(" memcopy v2, v1, v3 align 4\n v4 = load.i64 v2 + 0 align 4\n ret v4");
    let never = body(" store v0, v2 + 0 align 4\n v4 = load.i64 v2 + 0 align 4\n ret v4");
    assert!(one_way("").is_lost_in(&never).is_none());
    assert!(copied.is_lost_in(&never).is_none());
    assert_eq!(one_way(" store v0, v2 + 4 align 4\n").is_lost_in(&never).map(|x| x.1), Some(4));
    let padding = body(" store v0, v2 + 0 align 4\n v4 = load.i64 v2 + 0 align 4\n ret v4");
    assert!(padding.is_lost_in(&padding).is_none());
}

#[test]
fn noise_lies_in_every_byte_of_a_slot_before_the_first_instruction() {
    let text = "func @f(v0: i64) -> i64 export noinline {\n slot s0 15 align 1\nb0:\n v1 = slotaddr s0+0\n v2 = addr v1 + v0 * 1 + 0\n v3 = load.i8 v2 + 0 align 1\n v4 = zext.i64 v3\n ret v4\n}\n";
    let mut m = parse_module(text).unwrap();
    dream_opt::optimize(&mut m, &dream_opt::Opts { noise: true, verify: true, ..Default::default() });
    dream_ir::verify::module(&m).unwrap();
    let said = m.to_string();
    let first = said.lines().position(|l| l.contains("load")).unwrap();
    for (at, wide) in [(0, "i64"), (8, "i32"), (12, "i16"), (14, "i8")] {
        let stored = said.lines().position(|l| l.contains("store") && l.contains(&format!("+ {at} "))).unwrap_or_else(|| panic!("{wide} at {at}: {said}"));
        assert!(stored < first, "{said}");
    }
}
