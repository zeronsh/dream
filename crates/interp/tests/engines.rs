use dream_interp::*;
use dream_ir::{BinOp, Cc, Def, Inst, Module, Value, parse::parse_module, verify};
use std::cell::RefCell;
use std::rc::Rc;

fn load(name: &str) -> Module {
    let path = format!("{}/tests/ir/{name}.ir", env!("CARGO_MANIFEST_DIR"));
    let m = parse_module(&std::fs::read_to_string(path).unwrap()).unwrap();
    verify::module(&m).unwrap();
    m
}
fn both(m: &Module, args: &[Val]) -> Outcome {
    let f = m.find("main").unwrap();
    let a = Machine::new(m).call(f, args);
    let b = Vm::new(m).call(f, args);
    assert_eq!(a, b);
    a
}

#[test]
fn sample_programs() {
    let r = |n: &str, k: i64| both(&load(n), &[Val::i64(k)]).returned().unwrap()[0].as_i64();
    assert_eq!(r("fib", 1), 75025);
    assert_eq!(r("sieve", 1), 1028);
    assert_eq!(r("sum", 3), 0);
    r("mix", 1000);
    assert_eq!(r("fibers", 5), 205);
}

#[test]
fn truth_vectors() {
    let program = |result: &str, ty: &str| parse_module(&format!("func @main(v0: i64, v1: i64) -> {ty} {{\nb0:\n v2 = splat.i64x2 v0\n v3 = splat.i64x2 v1\n v4 = bitcast.i8x16 v2\n v5 = bitcast.i8x16 v3\n v6 = trunc.b1x16 v4\n v7 = trunc.b1x16 v5\n v8 = {result} v6, v7\n ret v8\n}}")).unwrap();
    let compares = Cc::ALL.iter().map(|cc| ("cmp.eq", "i8x16", Inst::Cmp(*cc, Value(6), Value(7))));
    let operations = BinOp::ALL.iter().map(|op| ("xor", "b1x16", Inst::Bin(*op, Value(6), Value(7))));
    let mut checked = 0;
    for (shape, ty, inst) in compares.chain(operations) {
        let mut m = program(shape, ty);
        let f = m.bodies.raw[0].as_mut().unwrap();
        let Def::Inst(at, _) = f.values[Value(8)].def else { unreachable!() };
        f.insts[at].op = inst;
        if verify::module(&m).is_ok() {
            both(&m, &[Val::i64(0x0100_0100_0101_0000), Val::i64(0x0001_0100_0100_0001)]);
            checked += 1;
        }
    }
    assert!(checked > Cc::ALL.len());
}

#[test]
fn deep_recursion_traps() {
    let m = parse_module("func @main(v0: i64) -> i64 {\nb0:\n v1 = call @main(v0)\n ret v1\n}").unwrap();
    assert!(matches!(both(&m, &[Val::i64(1)]), Outcome::Trapped(dream_ir::TrapCode::StackOverflow, _)));
}

#[test]
fn fuel_stops_loops() {
    let m = parse_module("func @main() {\nb0:\n jump b1\nb1:\n jump b1\n}").unwrap();
    let f = m.find("main").unwrap();
    let limits = Limits { fuel: 10_000, ..Limits::default() };
    assert_eq!(Vm::with(&m, limits, Box::new(NoHost)).call(f, &[]), Outcome::OutOfFuel);
}

#[test]
fn trap_positions() {
    let mut m = parse_module("func @main(v0: i64) -> i64 {\nb0:\n v1 = add v0, v0\n v2 = ck.sadd v1, v1\n v3 = iconst.i64 9\n v4 = cmp.ult v2, v3\n check.bounds v4\n ret v2\n}").unwrap();
    for (i, s) in m.bodies.raw[0].as_mut().unwrap().spans.iter_mut().enumerate() {
        *s = dream_base::Span::new(i as u32 * 10, i as u32 * 10 + 5);
    }
    assert!(matches!(both(&m, &[Val::i64(1 << 61)]), Outcome::Trapped(dream_ir::TrapCode::Overflow, s) if s.lo == 10));
    assert!(matches!(both(&m, &[Val::i64(3)]), Outcome::Trapped(dream_ir::TrapCode::Bounds, s) if s.lo == 40));
}

struct Recorder(Rc<RefCell<Vec<u8>>>);
impl Host for Recorder {
    fn syscall(&mut self, mem: &mut dyn HostMem, args: &[i64]) -> Res<i64> {
        match args[0] {
            1 => {
                self.0.borrow_mut().extend(mem.read(args[2] as u64, args[3] as u64)?);
                Ok(args[3])
            }
            9 => Ok(mem.alloc(args[2] as u64, 4096)? as i64),
            n => Err(Stop::Unsupported(format!("syscall {n}"))),
        }
    }
    fn call(&mut self, _: &mut dyn HostMem, _: dream_ir::FuncId, name: &str, args: &[Val]) -> Res<Result<Vec<Val>, Vec<Val>>> {
        assert_eq!(name, "twice");
        Ok(if args[0].as_i64() < 0 { Err(vec![Val::i32(-1)]) } else { Ok(vec![Val::i64(args[0].as_i64() * 2)]) })
    }
}

#[test]
fn hosts() {
    let m = load("host");
    let f = m.find("main").unwrap();
    for n in [20, -3] {
        let logs = [0; 2].map(|_| Rc::new(RefCell::new(vec![])));
        let a = Machine::with(&m, Limits::default(), Box::new(Recorder(logs[0].clone()))).unwrap().call(f, &[Val::i64(n)]);
        let b = Vm::with(&m, Limits::default(), Box::new(Recorder(logs[1].clone()))).call(f, &[Val::i64(n)]);
        assert_eq!(a, b);
        assert_eq!(a, Outcome::Returned(vec![Val::i64(if n < 0 { -1 } else { 40 })]));
        assert_eq!(*logs[0].borrow(), b"hihi");
        assert_eq!(*logs[1].borrow(), b"hihi");
    }
    assert!(matches!(both(&m, &[Val::i64(1)]), Outcome::Unsupported(_)));
}
