use dream_interp::comptime::*;
use dream_interp::*;
use dream_ir::{FuncId, Module, Sym, parse::parse_module, verify};

struct Heap;
impl Host for Heap {
    fn call(&mut self, mem: &mut dyn HostMem, _: FuncId, _: &str, args: &[Val]) -> Res<Result<Vec<Val>, Vec<Val>>> {
        Ok(Ok(vec![Val::i64(mem.alloc(args[0].bits(), 8)? as i64)]))
    }
}
fn module() -> Module {
    let m = parse_module(include_str!("ir/list.ir")).unwrap();
    verify::module(&m).unwrap();
    m
}
fn shapes() -> Vec<Shape> {
    let node = Shape { size: 16, align_log2: 3, fields: vec![(8, Field::Ptr { to: 0, count: Count::Fixed(1) })] };
    let byte = Shape { size: 1, align_log2: 0, fields: vec![] };
    let root = Shape {
        size: 48,
        align_log2: 3,
        fields: vec![
            (0, Field::Ptr { to: 0, count: Count::Fixed(1) }),
            (8, Field::Ptr { to: 1, count: Count::At(8) }),
            (24, Field::Func),
            (32, Field::Ptr { to: 1, count: Count::At(8) }),
        ],
    };
    vec![node, byte, root, Shape { size: 16, align_log2: 3, fields: vec![] }]
}

#[test]
fn results_become_globals() {
    let mut m = module();
    let image = {
        let mut vm = Vm::with(&m, Limits::default(), Box::new(Heap));
        evaluate(&mut vm, m.find("build").unwrap(), Returns::Pointer, &shapes(), 2).unwrap()
    };
    assert_eq!(image.blobs.len(), 3);
    let callback = m.find("callback").unwrap();
    assert!(image.blobs[0].links.contains(&(24, Link::Sym(Sym::Func(callback)), 0)));
    assert_eq!(image.blobs[0].data[32], 1);
    let g = image.into_globals(&mut m, "root");
    verify::module(&m).unwrap();
    let mut k = Machine::new(&m);
    let p = k.global(g);
    assert_eq!(k.call(m.find("check").unwrap(), &[p]), Outcome::Returned(vec![Val::i64(15 + b'e' as i64)]));
}

#[test]
fn escaping_locals_are_rejected() {
    let m = module();
    let mut vm = Vm::new(&m);
    let s = [Shape { size: 8, align_log2: 3, fields: vec![(0, Field::Ptr { to: 1, count: Count::Fixed(1) })] }, Shape { size: 8, align_log2: 3, fields: vec![] }];
    assert!(matches!(evaluate(&mut vm, m.find("escape").unwrap(), Returns::Pointer, &s, 0), Err(Error::DanglingResult(_))));
}

#[test]
fn scalar_results() {
    let m = module();
    let mut vm = Vm::new(&m);
    let i = evaluate(&mut vm, m.find("pair").unwrap(), Returns::Scalars(&[0, 8]), &shapes(), 3).unwrap();
    assert_eq!(i.blobs[0].data, [5, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0]);
}
