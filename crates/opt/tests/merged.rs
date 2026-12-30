use dream_ir::{parse::parse_module, verify};
use dream_opt::{Opts, optimize};

const BODY: &str = "b0:\n v1 = iconst.i64 31\n v2 = mul v0, v1\n v3 = iconst.i64 7\n v4 = lshr v2, v3\n v5 = xor v4, v0\n ret v5\n}\n";

#[test]
fn equal_functions_are_one_only_where_they_begin_at_the_same_multiple() {
    let functions: String = ["f", "g", "h", "k"].iter().zip([64, 64, 256, 1]).map(|(name, align)| format!("func @{name}(v0: i64) -> i64 noinline{} {{\n{BODY}", if align > 1 { format!(" align {align}") } else { String::new() })).collect();
    let calls = "func @main(v0: i64) -> i64 export {\nb0:\n v1 = call @f(v0)\n v2 = call @g(v1)\n v3 = call @h(v2)\n v4 = call @k(v3)\n ret v4\n}\n";
    for size in [false, true] {
        let mut m = parse_module(&(functions.clone() + calls)).unwrap();
        verify::module(&m).unwrap();
        optimize(&mut m, &Opts { small: size, verify: true, ..Opts::default() });
        let text = m.to_string();
        let main = &text[text.find("func @main").unwrap()..];
        let called: Vec<&str> = main.lines().filter_map(|l| l.split_once("call @")).map(|l| &l.1[..1]).collect();
        assert_eq!(called.len(), 4, "{main}");
        assert!(called[0] == called[1] && called[1] != called[2] && called[2] != called[3] && called[1] != called[3], "{called:?}\n{text}");
        for (name, align) in [(called[0], "align 64"), (called[2], "align 256")] {
            let head = text.lines().find(|l| l.starts_with(&format!("func @{name}("))).unwrap();
            assert!(head.contains(align), "{head}");
        }
    }
}

#[test]
fn a_function_whose_address_is_compared_is_one_with_no_other() {
    let functions: String = [("f", " apart"), ("g", ""), ("h", " apart"), ("k", "")].iter().map(|(name, how)| format!("func @{name}(v0: i64) -> i64 noinline{how} {{\n{BODY}")).collect();
    let which = "func @main(v0: ptr) -> i64 export {\nb0:\n v1 = funcaddr @f\n v2 = funcaddr @g\n v3 = funcaddr @h\n v4 = funcaddr @k\n store v1, v0+0\n store v2, v0+8\n store v3, v0+16\n store v4, v0+24\n v5 = iconst.i64 0\n ret v5\n}\n";
    for small in [false, true] {
        let mut m = parse_module(&(functions.clone() + which)).unwrap();
        verify::module(&m).unwrap();
        assert!(m.to_string().matches(" apart").count() == 2, "{m}");
        optimize(&mut m, &Opts { small, verify: true, ..Opts::default() });
        let text = m.to_string();
        let main = &text[text.find("func @main").unwrap()..];
        let named = |name: &str| main.matches(&format!("funcaddr @{name}\n")).count();
        assert!(named("f") == 1 && named("h") == 1 && named("g") + named("k") == 1, "{text}");
    }
}

#[test]
fn equal_functions_of_a_chain_are_one_unless_they_pick_the_next_by_its_address() {
    let step = |name: &str, next: &str| format!("func @{name}(v0: i64, v1: ptr) chain -> i64 noinline {{\nb0:\n v2 = iconst.i64 31\n v3 = mul v0, v2\n store v3, v1+0\n {next}\n}}\n");
    let last = |name: &str| format!("func @{name}(v0: i64, v1: ptr) chain -> i64 noinline {{\nb0:\n v2 = load.i64 v1+0\n v3 = xor v2, v0\n store v3, v1+8\n ret v3\n}}\n");
    let by_address = "v4 = load.ptr v1+16\n tailcall v4:sig0(v3, v1)";
    let hands_on = format!("func @r(v0: i64, v1: ptr) chain -> i64 noinline {{\nb0:\n v2 = iconst.i64 7\n v3 = add v0, v2\n {by_address}\n}}\n");
    for (way, wanted) in [("a known one", 1), ("by its address", 2), ("by one that takes its address", 2)] {
        let next = |to: &str| match way {
            "a known one" => format!("tailcall @{to}(v3, v1)"),
            "by its address" => String::from(by_address),
            _ => String::from("tailcall @r(v3, v1)"),
        };
        let calls = "func @main(v0: i64, v1: ptr) -> i64 export {\nb0:\n v2 = call @f(v0, v1)\n v3 = call @g(v2, v1)\n ret v3\n}\n";
        let text = format!("sig 0 (i64, ptr) chain -> i64\n{}{}{}{}{hands_on}{calls}", step("f", &next("p")), step("g", &next("q")), last("p"), last("q"));
        for small in [false, true] {
            let mut m = parse_module(&text).unwrap();
            verify::module(&m).unwrap();
            optimize(&mut m, &Opts { small, verify: true, ..Opts::default() });
            let text = m.to_string();
            let main = &text[text.find("func @main").unwrap()..];
            let called: std::collections::BTreeSet<&str> = main.lines().filter_map(|l| l.split_once("call @")).map(|l| &l.1[..1]).collect();
            assert_eq!(called.len(), wanted, "{way}: {text}");
        }
    }
}
