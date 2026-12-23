use dream_interp::{Limits, Machine, NoHost, Outcome, Val};
use dream_ir::{Module, TrapCode, parse};
use dream_opt::{Opts, optimize_with, pass_named};

const LARGEST: i32 = -1;

fn run(m: &Module, args: [i32; 4]) -> Outcome {
    let mut machine = Machine::with(m, Limits::default(), Box::new(NoHost)).unwrap();
    machine.call(m.find("rows").unwrap(), &args.map(Val::i32))
}

#[test]
fn the_first_mistake_of_a_loop_over_rows_is_the_one_told() {
    let before = parse::parse_module(include_str!("passes/loops/rows-of-words.ir")).unwrap();
    let mut after = before.clone();
    optimize_with(&mut after, &Opts { verify: true, ..Opts::default() }, &[pass_named("loops").unwrap()]);
    let told = |args: [i32; 4], wanted: Option<TrapCode>| {
        let (x, y) = (run(&before, args), run(&after, args));
        let code = |o: &Outcome| match o {
            Outcome::Trapped(code, _) => Some(*code),
            _ => None,
        };
        assert_eq!((code(&x), code(&y)), (wanted, wanted), "{args:?}: {x:?} became {y:?}");
        assert!(wanted.is_some() || format!("{x:?}") == format!("{y:?}"), "{args:?}: {x:?} became {y:?}");
    };
    told([0, 7, 7, 0], None);
    told([9, 100, 7, 1000], None);
    told([9, 100, 7, 807], Some(TrapCode::Bounds));
    told([2, 1 << 31, 5, LARGEST], None);
    told([3, 1 << 31, 5, LARGEST], Some(TrapCode::Overflow));
    told([9, 1 << 30, 5, (1 << 30) + 9], Some(TrapCode::Bounds));
    told([9, 1 << 30, 5, LARGEST], Some(TrapCode::Overflow));
    told([2, LARGEST, 1, LARGEST], Some(TrapCode::Overflow));
    told([2, LARGEST, 0, LARGEST], Some(TrapCode::Bounds));
    told([1 << 16, 1 << 16, 0, LARGEST], None);
}

#[test]
fn a_byte_compared_in_words_is_right_for_every_byte() {
    let mut in_words = 0;
    for op in ["sub", "add"] {
        for k in [1u8, 2, 48, 127, 128, 200, 255] {
            let by = if op == "sub" { k } else { k.wrapping_neg() };
            for cc in ["ult", "ule", "ugt", "uge", "eq", "ne"] {
                for c in [0u8, 1, 10, 127, 128, 255, by.wrapping_neg(), by.wrapping_neg().wrapping_sub(1), by.wrapping_neg().wrapping_add(1)] {
                    let text = format!(
                        "func @f(v0: ptr) -> i64 export {{\nb0:\n v1 = load.i8 v0 + 0 align 1\n v2 = iconst.i8 {}\n v3 = {op} v1, v2\n v4 = iconst.i8 {}\n v5 = cmp.{cc} v3, v4\n v6 = zext.i64 v5\n v7 = zext.i64 v3\n v8 = iconst.i64 8\n v9 = shl v7, v8\n v10 = or v9, v6\n ret v10\n}}\n",
                        k as i8, c as i8
                    );
                    let mut m = parse::parse_module(&text).unwrap();
                    optimize_with(&mut m, &Opts { verify: true, ..Opts::default() }, &[pass_named("count-in-words").unwrap()]);
                    in_words += (!m.to_string().contains(&format!("cmp.{cc} v3"))) as u32;
                    let f = m.find("f").unwrap();
                    for x in 0..=255u8 {
                        let mut machine = Machine::with(&m, Limits::default(), Box::new(NoHost)).unwrap();
                        let place = machine.buffer(&[x], 1).unwrap();
                        let less = if op == "sub" { x.wrapping_sub(k) } else { x.wrapping_add(k) };
                        let holds = match cc {
                            "ult" => less < c,
                            "ule" => less <= c,
                            "ugt" => less > c,
                            "uge" => less >= c,
                            "eq" => less == c,
                            _ => less != c,
                        };
                        match machine.call(f, &[place]) {
                            Outcome::Returned(v) => assert_eq!(v[0].w[0], (less as u64) << 8 | holds as u64, "{x}\n{m}"),
                            o => panic!("{o:?}\n{m}"),
                        }
                    }
                }
            }
        }
    }
    assert!(in_words > 300, "{in_words}");
}
