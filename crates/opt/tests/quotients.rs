use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::{Type, parse::parse_module, verify};
use dream_opt::{Opts, optimize};

fn quotient(narrow: bool, bits: u32, d: u64, rest: bool) -> String {
    let (op, ty) = (if rest { "urem" } else { "udiv" }, format!("i{bits}"));
    let (read, given) = if bits == 32 { ("", "v0") } else { (" v1 = zext.i64 v0\n", "v1") };
    let k = if bits == 32 { d as u32 as i32 as i64 } else { d as i64 };
    format!("{}func @f(v0: i32) -> {ty} export {{\nb0:\n{read} v2 = iconst.{ty} {k}\n v3 = {op} {given}, v2\n ret v3\n}}\n", if narrow { "narrow\n\n" } else { "" })
}

#[test]
fn quotients_by_constants_are_right_at_every_edge() {
    let r = &mut Rng::new(5);
    let mut wide = 0;
    for turn in 0..1500u64 {
        let d = match turn {
            0..200 => turn + 2,
            200..260 => (1u64 << (3 + turn % 29)) + turn % 3 - 1,
            _ => (r.int(32) >> r.below(30)).max(2),
        };
        for (narrow, bits, rest) in [(true, 32, false), (true, 64, false), (true, 32, true), (false, 32, false), (false, 64, true)] {
            let text = quotient(narrow, bits, d, rest);
            let mut m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
            optimize(&mut m, &Opts::default());
            verify::module(&m).unwrap();
            wide += (narrow && m.to_string().contains("mulhi")) as u32;
            let f = m.find("f").unwrap();
            let most = u32::MAX as u64;
            let last = most / d * d;
            for x in [0, 1, d - 1, d, d + 1, 2 * d - 1, 2 * d, last - 1, last, last.saturating_sub(d), most - 1, most, r.int(32), r.int(32) / d * d, (r.int(32) / d * d).wrapping_sub(1)] {
                let x = x & most;
                let wanted = if rest { x % d } else { x / d };
                match Machine::new(&m).call(f, &[Val::new(Type::I32, x)]) {
                    Outcome::Returned(v) => assert_eq!(v[0].w[0], wanted, "{x} by {d}\n{m}"),
                    o => panic!("{o:?}\n{m}"),
                }
            }
        }
    }
    assert_eq!(wide, 0);
}
