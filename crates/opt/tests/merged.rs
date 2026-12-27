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
