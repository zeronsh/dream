#![cfg(all(target_arch = "x86_64", any(target_os = "linux", target_os = "freebsd")))]

mod common;
use common::compile_all;
use dream_fast::jit::Jit;
use dream_ir::foreign::{Agreement, Shape, Way, agree};
use dream_ir::parse::parse_module;
use dream_ir::*;

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq)]
struct Mixed {
    a: i64,
    b: f64,
}
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq)]
struct Large {
    a: i64,
    b: f64,
    c: i32,
}

extern "C" fn many(a: i32, b: f64, m: Mixed, c: i64, d: i64, e: i64, n: Mixed, f: i64, g: f32, l: Large, h: i64) -> i64 {
    let floats = b + m.b * 2.0 + n.b * 3.0 + g as f64 * 4.0 + l.b * 5.0;
    a as i64 + m.a * 3 + c * 5 + d * 7 + e * 11 + n.a * 13 + f * 17 + l.a * 19 + l.c as i64 * 23 + h * 29 + floats as i64
}
extern "C" fn swapped(m: Mixed) -> Mixed {
    Mixed { a: m.b as i64, b: m.a as f64 }
}
extern "C" fn enlarged(a: i64, b: f64) -> Large {
    Large { a: a + 1, b: b + 1.0, c: 77 }
}

fn shape(size: u32, scalars: &[(u32, Type)]) -> Shape {
    Shape { size, align: 8, align_of_parts: 8, is_record: true, has_gaps: false, stays_whole: false, narrow: None, scalars: scalars.to_vec(), fields: scalars.len() }
}
fn mixed() -> Shape {
    shape(16, &[(0, Type::I64), (8, Type::F64)])
}
fn large() -> Shape {
    shape(24, &[(0, Type::I64), (8, Type::F64), (16, Type::I32)])
}

fn text_of(a: &Agreement) -> String {
    let mut m = Module::default();
    m.sigs.push(a.sig.clone());
    m.to_string().lines().find(|l| l.starts_with("sig")).unwrap().to_string()
}

fn both(text: &str, check: impl Fn(&Jit, &Module)) {
    let m = parse_module(text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    dream_ir::verify::module(&m).unwrap();
    let debug: Vec<_> = m.bodies.iter_enumerated().map(|(id, f)| f.as_ref().map(|f| dream_fast::compile(&m, id, f))).collect();
    check(&Jit::link(&m, &debug), &m);
    for cpu in common::runnable() {
        check(&Jit::link(&m, &compile_all(&m, cpu, 0)), &m);
    }
}

#[test]
fn records_and_scalars_arrive_in_a_c_function() {
    let (i, f) = (|t| Shape::scalar(t), Shape::scalar(Type::F64));
    let args = [i(Type::I32), f, mixed(), i(Type::I64), i(Type::I64), i(Type::I64), mixed(), i(Type::I64), Shape::scalar(Type::F32), large(), i(Type::I64)];
    let a = agree(Conv::SysV, &args, None, Some(&i(Type::I64))).unwrap();
    assert_eq!(a.sig.params.iter().filter(|p| p.has(Param::ON_STACK)).count(), 5);
    let text = format!(
        "{}
func @entry(v0: ptr, v1: ptr, v2: ptr, v3: ptr) sysv -> i64 {{
b0:
  v4 = load.i64 v1
  v5 = load.f64 v1 + 8
  v6 = load.i64 v2
  v7 = load.f64 v2 + 8
  v8 = load.i64 v3
  v9 = load.i64 v3 + 8
  v10 = load.i64 v3 + 16
  v11 = iconst.i32 -5
  v12 = iconst.i64 6
  v13 = iconst.i64 7
  v14 = iconst.i64 8
  v15 = iconst.i64 9
  v16 = iconst.i64 10
  v17 = fconst.f64 0x3ff8000000000000
  v18 = fconst.f32 0x40200000
  v20 = call v0:sig0(v11, v17, v4, v5, v12, v13, v14, v6, v7, v15, v18, v8, v9, v10, v16)
  ret v20
}}",
        text_of(&a)
    );
    let (m, n) = (Mixed { a: 100, b: 2.5 }, Mixed { a: 200, b: 3.5 });
    let l = Large { a: 300, b: 4.5, c: -3 };
    let expected = many(-5, 1.5, m, 6, 7, 8, n, 9, 2.5, l, 10);
    both(&text, |jit, module| {
        let entry: extern "C" fn(usize, &Mixed, &Mixed, &Large) -> i64 = unsafe { std::mem::transmute(jit.address(module.find("entry").unwrap())) };
        assert_eq!(entry(many as *const () as usize, &m, &n, &l), expected);
    });
}

#[test]
fn records_come_back_from_a_c_function() {
    let small = agree(Conv::SysV, &[mixed()], None, Some(&mixed())).unwrap();
    assert_eq!(small.sig.rets, [Type::I64, Type::F64]);
    let big = agree(Conv::SysV, &[Shape::scalar(Type::I64), Shape::scalar(Type::F64)], None, Some(&large())).unwrap();
    assert_eq!(big.result, Way::Address);
    let mut m = Module::default();
    m.sigs.push(small.sig);
    m.sigs.push(big.sig);
    let text = format!(
        "{m}
func @entry(v0: ptr, v1: ptr, v2: ptr, v3: ptr) sysv {{
b0:
  v4 = load.i64 v2
  v5 = load.f64 v2 + 8
  v6, v7 = call v0:sig0(v4, v5)
  store v6, v2
  store v7, v2 + 8
  v8 = call v1:sig1(v3, v4, v5)
  v9 = load.i64 v8
  store v9, v2 + 16
  ret
}}"
    );
    both(&text, |jit, module| {
        let entry: extern "C" fn(usize, usize, &mut [Mixed; 2], &mut Large) = unsafe { std::mem::transmute(jit.address(module.find("entry").unwrap())) };
        let mut at = [Mixed { a: 5, b: 9.0 }, Mixed { a: 0, b: 0.0 }];
        let mut l = Large { a: 0, b: 0.0, c: 0 };
        entry(swapped as *const () as usize, enlarged as *const () as usize, &mut at, &mut l);
        assert_eq!(at, [Mixed { a: 9, b: 5.0 }, Mixed { a: 6, b: 0.0 }]);
        assert_eq!(l, Large { a: 6, b: 10.0, c: 77 });
    });
}
