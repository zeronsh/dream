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
