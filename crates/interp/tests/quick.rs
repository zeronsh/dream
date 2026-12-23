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
