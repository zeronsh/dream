use dream_interp::Val;
use dream_interp::pure::{eval, quick};
use dream_interp::rng::Rng;
use dream_interp::sem::mask;
use dream_interp::val::{Pointer, Small};
use dream_ir::parse::parse_module;
use dream_ir::{BinOp, CastOp, Cc, CkOp, Fcc, Type, UnOp, Value, verify};

const TYPES: [Type; 9] = [Type::B1, Type::I8, Type::I16, Type::I32, Type::I64, Type::F32, Type::F64, Type::PTR, Type::PTR32];

fn operations() -> Vec<String> {
    let mut all: Vec<String> = ["select v2, v0, v1", "select v3, v0, v1", "addr v4 + v3 * 8 + -24", "addr v4 + 16"].map(String::from).to_vec();
    all.extend(TYPES.iter().filter(|t| !t.is_ptr()).map(|t| format!("{}.{t:?} 1", if t.is_float() { "fconst" } else { "iconst" })));
    all.extend(BinOp::ALL.iter().map(|o| format!("{o} v0, v1")));
    all.extend(UnOp::ALL.iter().map(|o| format!("{o} v0")));
    all.extend(CkOp::ALL.iter().flat_map(|o| [format!("ck.{o} v0, v1"), format!("ovf.{o} v0, v1")]));
    all.extend(Cc::ALL.iter().map(|o| format!("cmp.{o} v0, v1")));
    all.extend(Fcc::ALL.iter().map(|o| format!("fcmp.{o} v0, v1")));
    all.extend(CastOp::ALL.iter().flat_map(|o| TYPES.iter().map(move |t| format!("{o}.{t:?} v0"))));
    all
}

fn one_operation(params: &str, operation: &str) -> Option<dream_ir::Module> {
    let m = parse_module(&format!("func @main({params}) {{\nb0:\n v5 = {operation}\n ret\n}}")).ok()?;
    match verify::module(&m) {
        Err(why) if !why.contains("wider than 32 bytes in a signature") => None,
        _ => Some(m),
    }
}
fn result(m: &dream_ir::Module, given: &[Val]) -> Val {
    let f = m.bodies.raw[0].as_ref().unwrap();
    let node = f.insts.iter().next().unwrap();
    eval(f, &node.op, f.values[node.first].ty, |v| given[v.0 as usize]).unwrap().0
}
fn lane_of(v: &Val, i: u32) -> Val {
    Val::build(v.ty.scalar(), |_| (v.lane(i), v.lane_undef(i)))
}

#[test]
fn a_vector_operation_gives_in_each_lane_what_the_scalar_one_gives() {
    let mut r = Rng::new(2);
    let mut compared = 0;
    for one in [Type::I8, Type::I16, Type::I32, Type::I64, Type::F32, Type::F64] {
        for lanes in [2, 4, 8, 16, 32, 64].into_iter().filter(|n| (8..=64).contains(&(n * one.bytes()))) {
            let ty = one.vec(lanes);
            let mask_of = Type::int_of_bytes(one.bytes()).vec(lanes);
            let params = |ty: Type, mask: Type| format!("v0: {ty:?}, v1: {ty:?}, v2: {mask:?}, v3: i64, v4: i64");
            let mut operations: Vec<(String, bool)> = BinOp::ALL.iter().filter(|o| !o.is_div()).map(|o| (format!("{o} v0, v1"), false)).collect();
            operations.extend(Cc::ALL.iter().map(|o| (format!("cmp.{o} v0, v1"), true)));
            for (operation, compares) in operations {
                let (Some(vector), Some(scalar)) = (one_operation(&params(ty, mask_of), &operation), one_operation(&params(one, Type::B1), &operation)) else { continue };
                for turn in 0..200 {
                    let known = turn % 2 == 0;
                    let mut lanes_of = || {
                        let mut v = Val::new(ty, 0);
                        for i in 0..lanes {
                            let x = some(&mut r, one);
                            v.set_lane(i, x.w[0]);
                            v.set_lane_undef(i, if known { 0 } else { x.undef[0] });
                        }
                        v
                    };
                    let (a, b) = (lanes_of(), lanes_of());
                    let b = if turn % 5 == 0 { a } else { b };
                    let found = result(&vector, &[a, b]);
                    let wanted = Val::build(found.ty, |i| {
                        let x = result(&scalar, &[lane_of(&a, i), lane_of(&b, i)]);
                        let whole = |w: u64| if w == 0 { 0 } else { mask(one.scalar_bits()) };
                        if compares { (whole(x.w[0]), whole(x.undef[0])) } else { (x.w[0], x.undef[0]) }
                    });
                    assert_eq!(found, wanted, "{operation} of {a:?}, {b:?}");
                    compared += 1;
                }
            }
            let choice = one_operation(&params(ty, mask_of), "select v2, v0, v1").unwrap();
            let same = one_operation(&params(one, Type::B1), &format!("splat.{ty:?} v0")).unwrap();
            for turn in 0..200 {
                let mut lanes_of = |ty: Type| {
                    let mut v = Val::new(ty, 0);
                    for i in 0..lanes {
                        let x = some(&mut r, one);
                        v.set_lane(i, x.w[0]);
                        v.set_lane_undef(i, x.undef[0]);
                    }
                    v
                };
                let (a, b) = (lanes_of(ty), lanes_of(ty));
                let c = Val::build(mask_of, |i| (if a.lane(i) & 1 != 0 { mask(one.scalar_bits()) } else { 0 }, if turn % 2 == 0 { 0 } else { b.lane_undef(i) }));
                let wanted = Val::build(ty, |i| match (c.lane_undef(i), c.lane(i)) {
                    (0, 0) => (b.lane(i), b.lane_undef(i)),
                    (0, _) => (a.lane(i), a.lane_undef(i)),
                    _ => (a.lane(i), a.lane_undef(i) | b.lane_undef(i) | (a.lane(i) ^ b.lane(i))),
                });
                assert_eq!(result(&choice, &[a, b, c]), wanted, "select {c:?}, {a:?}, {b:?}");
                assert_eq!(result(&same, &[lane_of(&a, 0)]), Val::build(ty, |_| (a.lane(0), a.lane_undef(0))), "splat of {a:?}");
                compared += 2;
            }
        }
    }
    for lanes in [16, 32, 64] {
        let ty = Type::I8.vec(lanes);
        let shuffle = one_operation(&format!("v0: {ty:?}, v1: {ty:?}, v2: i64, v3: i64, v4: i64"), "shufbytes v0, v1").unwrap();
        for turn in 0..2000 {
            let mut bytes = |known: bool| Val::build(ty, |_| (r.int(8) & if r.below(4) == 0 { 0xff } else { 0x8f }, if known || r.below(8) != 0 { 0 } else { r.int(8) }));
            let (a, ix) = (bytes(turn % 2 == 0), bytes(turn % 3 != 0));
            let wanted = Val::build(ty, |i| {
                let from = i / 16 * 16 + ix.lane(i) as u32 % 16;
                match (ix.lane_undef(i), ix.lane(i) >> 7) {
                    (0, 0) => (a.lane(from), a.lane_undef(from)),
                    (0, _) => (0, 0),
                    _ => (0, 0xff),
                }
            });
            assert_eq!(result(&shuffle, &[a, ix]), wanted, "shuffle {a:?}, {ix:?}");
            compared += 1;
        }
    }
    assert!(compared > 100_000, "{compared}");
}

fn some(r: &mut Rng, ty: Type) -> Val {
    let m = mask(ty.scalar_bits());
    let undef = match r.below(6) {
        0 => m,
        1 => r.int(ty.scalar_bits()),
        _ => 0,
    };
    let bits = if ty.is_float() { r.float_bits(ty == Type::F32) } else { r.int(ty.scalar_bits()) };
    let mut v = Val::new(ty, bits & m & !undef);
    v.undef[0] = undef;
    v.prov = if ty.is_ptr() { r.below(4) as u32 } else { 0 };
    v
}

#[test]
fn the_quick_way_gives_what_the_general_one_gives() {
    let mut r = Rng::new(1);
    let mut compared = 0;
    for ty in TYPES {
        for operation in operations() {
            let narrow = ty == Type::PTR32;
            let pointer = if narrow { Type::PTR32 } else { Type::PTR };
            let text = format!("{}func @main(v0: {ty:?}, v1: {ty:?}, v2: b1, v3: i64, v4: {pointer:?}) {{\nb0:\n {} = {operation}\n ret\n}}", if narrow { "narrow\n" } else { "" }, if operation.starts_with("ovf") { "v5, v6" } else { "v5" });
            let Ok(m) = parse_module(&text) else { continue };
            if verify::module(&m).is_err() {
                continue;
            }
            let f = m.bodies.raw[0].as_ref().unwrap();
            let node = f.insts.iter().next().unwrap();
            let first = Value(5);
            for _ in 0..400 {
                let given = [some(&mut r, ty), some(&mut r, ty), some(&mut r, Type::B1), some(&mut r, Type::I64), some(&mut r, pointer)];
                let mut regs: Vec<Small> = given.iter().map(|v| v.small()).chain([Small::ZERO; 2]).collect();
                let general = eval(f, &node.op, f.values[first].ty, |v| given[v.0 as usize]);
                match quick(&node.op, f.values[first].ty, first, &mut regs) {
                    Ok(false) => continue,
                    Ok(true) => {
                        let (one, two) = general.unwrap_or_else(|e| panic!("{operation} of {given:?}: {e:?}"));
                        assert_eq!(regs[5].val(), one, "{operation} of {given:?}");
                        if f.values.len() > 6 {
                            assert_eq!(regs[6].val(), two, "{operation} of {given:?}");
                        }
                    }
                    Err(stop) => assert_eq!(Err(stop), general, "{operation} of {given:?}"),
                }
                compared += 1;
            }
        }
    }
    assert!(compared > 100_000, "{compared}");
}
