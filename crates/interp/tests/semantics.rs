use dream_interp::*;
use dream_ir::{TrapCode, Type, parse::parse_module, verify};

fn run(src: &str, args: &[Val]) -> Outcome {
    let m = parse_module(src).unwrap_or_else(|e| panic!("{e}\n{src}"));
    verify::module(&m).unwrap();
    let f = m.find("f").unwrap();
    Machine::new(&m).call(f, args)
}
fn expr(params: &str, ret: &str, body: &str, args: &[Val]) -> Vec<Val> {
    let last = body.trim().rsplit(';').next().unwrap().trim();
    let res = last.split('=').next().unwrap().trim();
    let src = format!("func @f({params}) -> {ret} {{\nb0:\n{}\n ret {res}\n}}", body.replace(';', "\n"));
    match run(&src, args) {
        Outcome::Returned(v) => v,
        o => panic!("{o:?}\n{src}"),
    }
}
fn is_ub(o: Outcome, why: &str) {
    match o {
        Outcome::UndefinedBehaviour(s) => assert!(s.contains(why), "{s}"),
        o => panic!("expected UB ({why}), got {o:?}"),
    }
}
fn trapped(o: Outcome, c: TrapCode) {
    assert!(matches!(o, Outcome::Trapped(k, _) if k == c), "{o:?}");
}

#[test]
fn integer_ops() {
    let two = |op: &str, a: Val, b: Val| expr(&format!("v0: {0:?}, v1: {0:?}", a.ty), &format!("{:?}", a.ty), &format!("v2 = {op} v0, v1"), &[a, b])[0];
    assert_eq!(two("add", Val::i8(127), Val::i8(1)), Val::i8(-128));
    assert_eq!(two("sdiv", Val::i32(-7), Val::i32(2)), Val::i32(-3));
    assert_eq!(two("srem", Val::i32(-7), Val::i32(2)), Val::i32(-1));
    assert_eq!(two("udiv", Val::i8(-1), Val::i8(2)), Val::i8(127));
    assert_eq!(two("shl", Val::i16(1), Val::i16(17)), Val::i16(2));
    assert_eq!(two("ashr", Val::i8(-128), Val::i8(3)), Val::i8(-16));
    assert_eq!(two("lshr", Val::i8(-128), Val::i8(3)), Val::i8(16));
    assert_eq!(two("rotl", Val::i8(-127), Val::i8(1)), Val::i8(3));
    assert_eq!(two("rotr", Val::i8(-127), Val::i8(1)), Val::i8(-64));
    assert_eq!(two("saddsat", Val::i8(100), Val::i8(100)), Val::i8(127));
    assert_eq!(two("ssubsat", Val::i8(-100), Val::i8(100)), Val::i8(-128));
    assert_eq!(two("uaddsat", Val::i8(-1), Val::i8(1)), Val::i8(-1));
    assert_eq!(two("usubsat", Val::i64(1), Val::i64(2)), Val::i64(0));
    assert_eq!(two("smulhi", Val::i64(-1), Val::i64(1)), Val::i64(-1));
    assert_eq!(two("umulhi", Val::i64(-1), Val::i64(-1)), Val::i64(-2));
    assert_eq!(two("andnot", Val::i32(7), Val::i32(2)), Val::i32(5));
    assert_eq!(two("umin", Val::i8(-1), Val::i8(1)), Val::i8(1));
}

#[test]
fn unary_and_casts() {
    let one = |op: &str, ret: &str, a: Val| expr(&format!("v0: {:?}", a.ty), ret, &format!("v1 = {op} v0"), &[a])[0];
    assert_eq!(one("clz", "i16", Val::i16(1)), Val::i16(15));
    assert_eq!(one("ctz", "i32", Val::i32(0)), Val::i32(32));
    assert_eq!(one("popcnt", "i8", Val::i8(-1)), Val::i8(8));
    assert_eq!(one("bswap", "i16", Val::i16(0x1234)), Val::i16(0x3412));
    assert_eq!(one("bitrev", "i8", Val::i8(1)), Val::i8(-128));
    assert_eq!(one("abs", "i8", Val::i8(-128)), Val::i8(-128));
    assert_eq!(one("not", "b1", Val::b1(true)), Val::b1(false));
    assert_eq!(one("sext.i64", "i64", Val::i8(-3)), Val::i64(-3));
    assert_eq!(one("sext.i8", "i8", Val::b1(true)), Val::i8(-1));
    assert_eq!(one("zext.i64", "i64", Val::i8(-3)), Val::i64(253));
    assert_eq!(one("trunc.b1", "b1", Val::i64(2)), Val::b1(false));
    assert_eq!(one("fptosi.i8", "i8", Val::f64(1e9)), Val::i8(127));
    assert_eq!(one("fptoui.i32", "i32", Val::f64(-5.0)), Val::i32(0));
    assert_eq!(one("fptosi.i64", "i64", Val::f64(f64::NAN)), Val::i64(0));
    assert_eq!(one("uitofp.f32", "f32", Val::i64(-1)), Val::f32(18446744073709551615.0));
    assert_eq!(one("fround", "f64", Val::f64(2.5)), Val::f64(2.0));
    assert_eq!(one("fneg", "f32", Val::f32(0.0)), Val::f32(-0.0));
}

#[test]
fn float_ops() {
    let two = |op: &str, a: f64, b: f64| expr("v0: f64, v1: f64", "f64", &format!("v2 = {op} v0, v1"), &[Val::f64(a), Val::f64(b)])[0].as_f64();
    assert!(two("fmin", 1.0, f64::NAN).is_nan());
    assert_eq!(two("fmin", f64::NAN, 1.0), 1.0);
    assert!(two("fmax", 0.0, -0.0).is_sign_negative());
    assert_eq!(two("fcopysign", 3.0, -0.0), -3.0);
    let r = expr("v0: f64", "b1", "v1 = fcmp.une v0, v0", &[Val::f64(f64::NAN)]);
    assert_eq!(r[0], Val::b1(true));
}

#[test]
fn vectors() {
    let v = Val::from_bytes(Type::I32.vec(4), &[1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 255, 255, 255, 255]);
    let r = expr("v0: i32x4", "i32", "v1 = reduce.add v0", &[v]);
    assert_eq!(r[0], Val::i32(5));
    let r = expr("v0: i32x4", "i32", "v1 = iconst.i32 0; v2 = splat.i32x4 v1; v3 = cmp.slt v0, v2; v4 = movemask v3", &[v]);
    assert_eq!(r[0], Val::i32(8));
    let r = expr("v0: i32x4", "i32x4", "v1 = shuffle v0, v0, x03020100", &[v]);
    assert_eq!((0..4).map(|i| r[0].lane(i)).collect::<Vec<_>>(), [0xffffffff, 3, 2, 1]);
    let r = expr("v0: i32x4", "i32", "v1 = shuffle v0, v0, x0307; v2 = extract v1, 1", &[v]);
    assert_eq!(r[0], Val::i32(-1));
    let r = expr("v0: i32x4", "i64x2", "v1 = bitcast.i64x2 v0", &[v]);
    assert_eq!(r[0].lane(0), 0x2_0000_0001);
}

#[test]
fn a_carry_is_known_when_no_undefined_bit_changes_it() {
    let with = |op: &str, a: Val, b: Val, c: Val| {
        let r = expr("v0: i64, v1: i64, v2: b1", "i64, b1", &format!("v3, v4 = {op} v0, v1, v2"), &[a, b, c]);
        (r[0].undef[0], r[1])
    };
    let unknown = Val::uninit(Type::B1);
    assert_eq!(with("carry.add", Val::i64(1), Val::i64(0), unknown), (u64::MAX, Val::b1(false)));
    assert_eq!(with("carry.add", Val::i64(-1), Val::i64(1), unknown), (u64::MAX, Val::b1(true)));
    assert!(with("carry.add", Val::i64(-1), Val::i64(0), unknown).1.is_undef());
    assert_eq!(with("carry.sub", Val::i64(1), Val::i64(0), unknown), (u64::MAX, Val::b1(false)));
    assert!(with("carry.sub", Val::i64(5), Val::i64(5), unknown).1.is_undef());
    let mut high = Val::i64(0);
    high.undef[0] = 0xff00;
    assert_eq!(with("carry.add", high, Val::i64(7), Val::b1(true)), (!0xff, Val::b1(false)));
    assert!(with("carry.sub", high, Val::i64(7), Val::b1(false)).1.is_undef());
}

#[test]
fn traps_and_division() {
    let src = "func @f(v0: i64, v1: i64) -> i64 {\nb0:\n v2 = ck.smul v0, v1\n v3 = sdiv v0, v1\n ret v3\n}";
    trapped(run(src, &[Val::i64(i64::MAX), Val::i64(2)]), TrapCode::Overflow);
    is_ub(run(src, &[Val::i64(3), Val::i64(0)]), "division");
    assert_eq!(run(src, &[Val::i64(7), Val::i64(2)]), Outcome::Returned(vec![Val::i64(3)]));
    let src = "func @f(v0: i64) {\nb0:\n v1 = iconst.i64 5\n v2 = cmp.ult v0, v1\n check.bounds v2\n v3 = iconst.i64 3\n v4 = cmp.ult v0, v3\n assume v4\n ret\n}";
    trapped(run(src, &[Val::i64(9)]), TrapCode::Bounds);
    is_ub(run(src, &[Val::i64(4)]), "assumption");
    assert_eq!(run(src, &[Val::i64(1)]), Outcome::Returned(vec![]));
}

#[test]
fn memory_rules() {
    let slot = |body: &str| run(&format!("func @f(v0: i64) -> i64 {{\n slot s0 16 align 8\nb0:\n v1 = slotaddr s0+0\n{body}\n}}"), &[Val::i64(5)]);
    assert_eq!(slot(" store v0, v1 + 8 align 8\n v2 = load.i64 v1 + 8 align 8\n ret v2"), Outcome::Returned(vec![Val::i64(5)]));
    is_ub(slot(" store v0, v1 + 16 align 8\n ret v0"), "out-of-bounds");
    is_ub(slot(" store v0, v1 + -8 align 8\n ret v0"), "out-of-bounds");
    is_ub(slot(" store v0, v1 + 4 align 8\n ret v0"), "misaligned");
    assert_eq!(slot(" store v0, v1 + 4 align 4\n ret v0"), Outcome::Returned(vec![Val::i64(5)]));
    is_ub(slot(" v2 = load.i64 v1 + 0 align 8\n v3 = cmp.eq v2, v0\n br v3, b1, b1\nb1:\n ret v0"), "uninitialized");
    is_ub(slot(" v2 = load.ptr v1 + 0 align 8\n v3 = load.i64 v2 + 0 align 8\n ret v0"), "uninitialized");
    is_ub(slot(" v2 = iconst.i64 12\n v3 = addr v1 + 4\n memcopy v3, v1, v2 align 1\n ret v0"), "overlapping");
    let r = slot(" v2 = iconst.i8 7\n store v2, v1 + 0 align 1\n v3 = load.i64 v1 + 0 align 8\n v4 = iconst.i64 255\n v5 = and v3, v4\n ret v5");
    assert_eq!(r, Outcome::Returned(vec![Val::i64(7)]));
}

#[test]
fn dangling_slot() {
    let src = "func @g() -> ptr {\n slot s0 8 align 8\nb0:\n v0 = slotaddr s0+0\n ret v0\n}\nfunc @f() -> i64 {\nb0:\n v0 = call @g()\n v1 = load.i64 v0 + 0 align 8\n ret v1\n}";
    is_ub(run(src, &[]), "no longer live");
}

struct Freeing;
impl Host for Freeing {
    fn syscall(&mut self, mem: &mut dyn HostMem, args: &[i64]) -> Res<i64> {
        if args[0] == 9 {
            return Ok(mem.alloc(64, 8)? as i64);
        }
        mem.free(args[1] as u64)?;
        Ok(0)
    }
}

#[test]
fn an_owner_gives_back_the_memory_it_was_handed() {
    let freed = |flags: &str, before: &str| {
        let src = format!(
            "func @g(v0: ptr {flags}) {{\nb0:\n {before}\n v1 = iconst.i64 11\n v2 = ptrtoint.i64 v0\n v3 = syscall(v1, v2)\n ret\n}}\n\
             func @f() {{\nb0:\n v0 = iconst.i64 9\n v1 = syscall(v0)\n v2 = inttoptr.ptr v1\n store v0, v2 + 0 align 8\n call @g(v2)\n ret\n}}\n"
        );
        let m = parse_module(&src).unwrap_or_else(|e| panic!("{e}\n{src}"));
        verify::module(&m).unwrap();
        Machine::with(&m, Limits::default(), Box::new(Freeing)).ok().unwrap().call(m.find("f").unwrap(), &[])
    };
    let written = "v4 = iconst.i64 5\n store v4, v0 + 0 align 8";
    let read = "v4 = load.i64 v0 + 0 align 8";
    let claimed = "v4 = iconst.i64 1\n valid v0, v4 * 8\n v5 = load.i64 v0 + 0 align 8";
    for before in ["", written, read, claimed] {
        assert_eq!(freed("", before), Outcome::Returned(vec![]));
        assert_eq!(freed("noalias nonnull", before), Outcome::Returned(vec![]));
        is_ub(freed("noalias deref 8", before), "freeing");
    }
    is_ub(freed("readonly", ""), "freeing");
    is_ub(freed("noalias readonly", ""), "freeing");
}

const ALIASED: &str = "func @g(v0: ptr noalias, v1: ptr) -> i64 {\nb0:\n v2 = iconst.i64 1\n store v2, v0 + 0 align 8\n v3 = load.i64 v1 + 0 align 8\n ret v3\n}\n";

#[test]
fn noalias() {
    let main = |second: &str| format!("{ALIASED}func @f() -> i64 {{\n slot s0 16 align 8\nb0:\n v0 = slotaddr s0+0\n v1 = slotaddr s0+8\n v2 = iconst.i64 3\n store v2, v0 + 0 align 8\n store v2, v1 + 0 align 8\n v3 = call @g(v0, {second})\n v4 = load.i64 v0 + 0 align 8\n ret v4\n}}");
    is_ub(run(&main("v0"), &[]), "noalias");
    assert_eq!(run(&main("v1"), &[]), Outcome::Returned(vec![Val::i64(1)]));
}

#[test]
fn a_readonly_pointee_may_be_changed_and_restored_where_its_function_cannot_see_it() {
    let run_with = |inline: &str, last: i64| {
        let src = format!(
            "func @w(v0: ptr) {inline} {{\nb0:\n v1 = iconst.i64 9\n store v1, v0 + 0 align 8\n v2 = iconst.i64 {last}\n store v2, v0 + 0 align 8\n ret\n}}\n\
             func @g(v0: ptr readonly deref 8, v1: ptr) -> i64 {{\nb0:\n call @w(v1)\n v2 = load.i64 v0 + 0 align 8\n ret v2\n}}\n\
             func @f() -> i64 {{\n slot s0 8 align 8\nb0:\n v0 = slotaddr s0+0\n v2 = iconst.i64 3\n store v2, v0 + 0 align 8\n v3 = call @g(v0, v0)\n ret v3\n}}"
        );
        run(&src, &[])
    };
    assert!(matches!(run_with("noinline", 3), Outcome::Returned(v) if v[0].bits() == 3));
    is_ub(run_with("noinline", 4), "readonly");
    is_ub(run_with("", 3), "readonly");
}

#[test]
fn readonly_and_invariant() {
    let src = "func @g(v0: ptr readonly deref 8, v1: ptr) {\nb0:\n v2 = iconst.i64 1\n store v2, v1 + 0 align 8\n ret\n}\nfunc @f() -> i64 {\n slot s0 8 align 8\nb0:\n v0 = slotaddr s0+0\n v2 = iconst.i64 3\n store v2, v0 + 0 align 8\n call @g(v0, v0)\n ret v2\n}";
    is_ub(run(src, &[]), "readonly");
    let src = "func @f(v0: i64) -> i64 {\n slot s0 8 align 8\nb0:\n v1 = slotaddr s0+0\n store v0, v1 + 0 align 8\n v2 = load.i64 v1 + 0 align 8 invariant\n ret v2\n}";
    is_ub(run(src, &[Val::i64(1)]), "invariant");
    let src = "func @g(v0: ptr, v1: i64) -> i64 {\nb0:\n v2 = load.i64 v0 + 0 align 8 invariant\n v3 = add v2, v1\n store v3, v0 + 0 align 8\n ret v2\n}\nfunc @f(v0: i64) -> i64 {\n slot s0 8 align 8\nb0:\n v1 = slotaddr s0+0\n store v0, v1 + 0 align 8\n v2 = iconst.i64 0\n v3 = call @g(v1, v2)\n v4 = call @g(v1, v0)\n ret v3\n}";
    assert_eq!(run(src, &[Val::i64(0)]), Outcome::Returned(vec![Val::i64(0)]));
    is_ub(run(src, &[Val::i64(1)]), "invariant");
}

#[test]
fn what_grows_keeps_the_elements_and_makes_the_room_it_is_asked_for() {
    let src = |room: u32, body: &str, after: &str| {
        format!(
            "func @g(v0: ptr, v1: ptr, v2: i64, v3: i64, v4: i64) -> ptr, i64, i64 grows 8 {{\nb0:\n v5 = add v2, v4\n{body}\n}}\nfunc @f(v0: i64) -> i64 {{\n slot s0 {room} align 8\n slot s1 8 align 8\nb0:\n v1 = slotaddr s0+0\n v2 = slotaddr s1+0\n store v0, v2 + 0 align 8\n v3 = iconst.i64 1\n v4, v5, v6 = call @g(v1, v2, v3, v3, v3)\n v7 = load.i64 {after} + 0 align 8\n ret v7\n}}"
        )
    };
    let (copies, seven) = (" v6 = iconst.i64 8\n memcopy v0, v1, v6 align 8\n ret v0, v2, v5", [Val::i64(7)]);
    assert_eq!(run(&src(16, &copies, "v4"), &seven), Outcome::Returned(vec![Val::i64(7)]));
    is_ub(run(&src(16, " ret v0, v2, v5", "v4"), &seven), "other elements");
    is_ub(run(&src(16, &copies.replace("v2, v5", "v2, v2"), "v4"), &seven), "not promised");
    is_ub(run(&src(8, &copies, "v4"), &seven), "out-of-bounds");
    assert_ne!(run(&src(16, &copies, "v2"), &seven), Outcome::Returned(vec![Val::i64(7)]));
    let reuses = copies.replace(" ret", " v7 = iconst.i64 9\n store v7, v1 + 0 align 8\n ret");
    assert_eq!(run(&src(16, &reuses, "v2"), &seven), Outcome::Returned(vec![Val::i64(9)]));
}

#[test]
fn alias_classes() {
    let src = |o: i32| format!("func @f(v0: i64) -> i64 {{\n slot s0 16 align 8\n alias a0 domain 1\n alias a1 domain 1\nb0:\n v1 = slotaddr s0+0\n store v0, v1 + 0 align 8 alias a0\n store v0, v1 + {o} align 8 alias a1\n ret v0\n}}");
    is_ub(run(&src(0), &[Val::i64(1)]), "alias");
    assert_eq!(run(&src(8), &[Val::i64(1)]), Outcome::Returned(vec![Val::i64(1)]));
}

#[test]
fn pure_attribute() {
    let src = "func @g(v0: ptr) pure {\n slot s0 8 align 8\nb0:\n v1 = slotaddr s0+0\n v2 = iconst.i64 1\n store v2, v1 + 0 align 8\n store v2, v0 + 0 align 8\n ret\n}\nfunc @f() {\n slot s0 8 align 8\nb0:\n v0 = slotaddr s0+0\n call @g(v0)\n ret\n}";
    is_ub(run(src, &[]), "pure");
}

#[test]
fn invoke_and_tailcall() {
    let src = "func @g(v0: i64) -> i64 fails i32 {\nb0:\n v1 = iconst.i64 10\n v2 = cmp.ult v0, v1\n br v2, b1, b2\nb1:\n ret v0\nb2:\n v3 = iconst.i32 9\n fail v3\n}\nfunc @h(v0: i64) -> i64 fails i32 {\nb0:\n tailcall @g(v0)\n}\nfunc @f(v0: i64) -> i64 {\nb0:\n invoke @h(v0) ok b1(v0) err b2(v0)\nb1(v1: i64, v2: i64):\n v3 = add v1, v2\n ret v3\nb2(v4: i32, v5: i64):\n v6 = zext.i64 v4\n ret v6\n}";
    assert_eq!(run(src, &[Val::i64(4)]), Outcome::Returned(vec![Val::i64(8)]));
    assert_eq!(run(src, &[Val::i64(40)]), Outcome::Returned(vec![Val::i64(9)]));
}

#[test]
fn fuel_and_depth() {
    let m = parse_module("func @f() {\nb0:\n jump b1\nb1:\n jump b1\n}").unwrap();
    let mut k = Machine::with(&m, Limits { fuel: 1000, ..Limits::default() }, Box::new(NoHost)).ok().unwrap();
    assert_eq!(k.call(m.find("f").unwrap(), &[]), Outcome::OutOfFuel);
    trapped(run("func @f() {\nb0:\n call @f()\n ret\n}", &[]), TrapCode::StackOverflow);
}

#[test]
fn switch_stack() {
    assert_eq!(run(&include_str!("ir/fibers.ir").replace("@main", "@f"), &[Val::i64(1)]), Outcome::Returned(vec![Val::i64(201)]));
}

#[test]
fn globals_and_indirect_calls() {
    let src = "sig 0 (i64) -> i64\nglobal $t align 8 x0000000000000000 zero 8 reloc 0 @g+0 reloc 8 $n+4\nglobal $n align 4 x0100000002000000\nfunc @g(v0: i64) -> i64 {\nb0:\n v1 = add v0, v0\n ret v1\n}\nfunc @f(v0: i64) -> i64 {\nb0:\n v1 = global $t+0\n v2 = load.ptr v1 + 0 align 8\n v3 = call v2:sig0(v0)\n v4 = load.ptr v1 + 8 align 8\n v5 = load.i32 v4 + 0 align 4\n v6 = zext.i64 v5\n v7 = add v3, v6\n ret v7\n}";
    assert_eq!(run(src, &[Val::i64(20)]), Outcome::Returned(vec![Val::i64(42)]));
    is_ub(run("global $n align 4 x01000000\nfunc @f() {\nb0:\n v0 = global $n+0\n v1 = iconst.i32 1\n store v1, v0 + 0 align 4\n ret\n}", &[]), "read-only");
}

#[test]
fn valid_checks_the_whole_range() {
    let src = "func @f(v0: i64) {\n slot s0 16 align 8\nb0:\n v1 = slotaddr s0+4\n valid v1, v0\n ret\n}";
    assert_eq!(run(src, &[Val::i64(12)]), Outcome::Returned(vec![]));
    assert_eq!(run(src, &[Val::i64(0)]), Outcome::Returned(vec![]));
    is_ub(run(src, &[Val::i64(13)]), "out-of-bounds");
}

#[test]
fn accesses_apart_from_the_context() {
    let main = |second: &str| {
        format!(
            "func @g(v0: ptr nonnull ctx deref 8 align 8, v1: ptr) -> i64 {{\nb0:\n v2 = iconst.i64 1\n store v2, v1 + 0 align 8 apart\n v3 = load.i64 v0 + 0 align 8\n ret v3\n}}\nfunc @f() -> i64 {{\n slot s0 16 align 8\nb0:\n v0 = slotaddr s0+0\n v1 = slotaddr s0+8\n v2 = iconst.i64 3\n store v2, v0 + 0 align 8\n v3 = call @g(v0, {second})\n ret v3\n}}"
        )
    };
    is_ub(run(&main("v0"), &[]), "apart from the context");
    assert_eq!(run(&main("v1"), &[]), Outcome::Returned(vec![Val::i64(3)]));
}

#[test]
fn valid_elements_do_not_wrap() {
    let src = "func @f(v0: i64) {\n slot s0 16 align 8\nb0:\n v1 = slotaddr s0+0\n valid v1, v0 * 8\n ret\n}";
    assert_eq!(run(src, &[Val::i64(2)]), Outcome::Returned(vec![]));
    is_ub(run(src, &[Val::i64(3)]), "out-of-bounds");
    is_ub(run(src, &[Val::i64(1 << 61)]), "more valid elements");
}

#[test]
fn a_parameter_without_other_ways_to_its_memory_owns_it() {
    let src = |flags: &str, first: &str, second: &str, global: &str| {
        format!(
            "global $g align 8 {global}x0100000000000000\nfunc @g(v0: ptr {flags}, v1: ptr) {{\nb0:\n {first}\n {second}\n ret\n}}\nfunc @f() {{\nb0:\n v0 = global $g+0\n call @g(v0, v0)\n ret\n}}"
        )
    };
    let load = |v: u32, p: u32, more: &str| format!("v{v} = load.i64 v{p} + 0 align 8{more}");
    let (mine, other) = (load(2, 0, ""), load(3, 1, ""));
    assert_eq!(run(&src("", &mine, &other, "writable "), &[]), Outcome::Returned(vec![]));
    assert_eq!(run(&src("noalias readonly", &mine, &other, ""), &[]), Outcome::Returned(vec![]));
    assert_eq!(run(&src("noalias", &mine, "", "writable "), &[]), Outcome::Returned(vec![]));
    is_ub(run(&src("noalias", &mine, &other, "writable "), &[]), "noalias");
    is_ub(run(&src("noalias deref 8", "", &other, "writable "), &[]), "noalias");
    is_ub(run(&src("noalias", &mine, "", ""), &[]), "read-only");
    is_ub(run(&src("noalias deref 8", "", "", ""), &[]), "read-only");
    is_ub(run(&src("noalias", "v2 = iconst.i64 8\n valid v0, v2 * 1", &other, "writable "), &[]), "noalias");
    assert_eq!(run(&src("noalias", &load(2, 0, " ahead"), &other, "writable "), &[]), Outcome::Returned(vec![]));
    assert_eq!(run(&src("noalias", &load(2, 0, " ahead"), "", ""), &[]), Outcome::Returned(vec![]));
}

#[test]
fn a_large_place_that_is_claimed_again_and_again_costs_its_size_once() {
    let src = |claims: &str, last: &str| {
        format!(
            "func @g(v0: ptr noalias, v1: ptr) noinline {{
b0:
  v2 = iconst.i64 1000000
  v3 = iconst.i64 8
  v4 = iconst.i64 0
  jump b1(v4)
b1(v5: i64):
  {claims}
  v6 = iconst.i64 1
  v7 = add v5, v6
  v8 = cmp.ult v7, v2
  br v8, b1(v7), b2
b2:
  {last}
  ret
}}
func @f() {{
  slot s0 1000000 align 8
b0:
  v0 = slotaddr s0+0
  call @g(v0, v0)
  ret
}}"
        )
    };
    let run = |claims: &str, last: &str| run(&src(claims, last), &[]);
    let whole = "valid v0, v2 * 1";
    let two = "valid v0, v3 * 1\n  v9 = addr v0 + 800\n  valid v9, v3 * 2";
    let at = |o: u32| format!("store v3, v1 + {o} align 8");
    assert_eq!(run(whole, ""), Outcome::Returned(vec![]));
    is_ub(run(whole, &at(999992)), "noalias");
    is_ub(run(whole, &at(0)), "noalias");
    for claimed in [0, 800, 808] {
        is_ub(run(two, &at(claimed)), "noalias");
    }
    for free in [8, 792, 816] {
        assert_eq!(run(two, &at(free)), Outcome::Returned(vec![]));
    }
}

#[test]
fn a_load_made_ahead_of_a_forbidden_write_has_no_value() {
    let src = |first: &str, used: &str| {
        format!(
            "func @g(v0: ptr {first}, v1: ptr) -> i64 noinline {{
b0:
  v2 = load.i64 v0 + 0 align 8 ahead
  v3 = iconst.i64 9
  store v3, v1 + 0 align 8
  v4 = load.i64 v0 + 0 align 8 ahead
  v5 = iconst.i64 9
  v6 = cmp.eq {used}, v5
  br v6, b1, b2
b1:
  ret v5
b2:
  ret v2
}}
func @f() -> i64 {{
  slot s0 8 align 8
b0:
  v0 = slotaddr s0+0
  v1 = iconst.i64 4
  store v1, v0 + 0 align 8
  v2 = call @g(v0, v0)
  ret v2
}}"
        )
    };
    assert_eq!(run(&src("", "v4"), &[]), Outcome::Returned(vec![Val::i64(9)]));
    for first in ["readonly", "noalias"] {
        assert_eq!(run(&src(first, "v2"), &[]), Outcome::Returned(vec![Val::i64(4)]));
        is_ub(run(&src(first, "v4"), &[]), "uninitialized");
    }
}

#[test]
fn a_load_made_ahead_claims_nothing() {
    let src = |more: &str, at: u32| format!("func @g(v0: ptr readonly, v1: ptr) -> i64 {{\nb0:\n v2 = load.i64 v0 + {at} align 8{more}\n store v2, v1 + 0 align 8\n ret v2\n}}\nfunc @f(v0: i64) -> i64 {{\n slot s0 8 align 8\nb0:\n v1 = slotaddr s0+0\n store v0, v1 + 0 align 8\n v2 = call @g(v1, v1)\n ret v2\n}}");
    is_ub(run(&src("", 0), &[Val::i64(5)]), "readonly");
    assert_eq!(run(&src(" ahead", 0), &[Val::i64(5)]), Outcome::Returned(vec![Val::i64(5)]));
    is_ub(run(&src(" ahead", 8), &[Val::i64(5)]), "out-of-bounds");
}

#[test]
fn what_leads_from_the_context_stays_in_it() {
    let src = |at: u32| format!("func @g(v0: ptr ctx deref 8) -> i64 {{\nb0:\n v1 = addr v0 + {at}\n v2 = load.i64 v1 + 0 align 8\n ret v2\n}}\nfunc @f(v0: i64) -> i64 {{\n slot s0 16 align 8\nb0:\n v1 = slotaddr s0+0\n store v0, v1 + 0 align 8\n store v0, v1 + 8 align 8\n v2 = call @g(v1)\n ret v2\n}}");
    assert_eq!(run(&src(0), &[Val::i64(5)]), Outcome::Returned(vec![Val::i64(5)]));
    is_ub(run(&src(8), &[Val::i64(5)]), "context");
}

#[test]
fn masked_accesses() {
    let program = |body: &str| format!("func @f(v0: i64, v1: i32) -> i32 {{\n  slot s0 16 align 16\nb0:\n  v2 = slotaddr s0+0\n  v3 = iconst.i32 7\n  v4 = splat.i32x4 v3\n  store v4, v2 + 0 align 16\n  v5 = splat.i32x4 v1\n  v6 = vconst.i32x4 x00000000010000000200000003000000\n  v7 = cmp.slt v6, v5\n{body}\n}}");
    let go = |body: &str, n: i32| run(&program(body), &[Val::i64(0), Val::i32(n)]);
    let load = |off: i32| format!("  v8 = maskload.i32x4 v7, v2 + {off} align 4\n  v9 = reduce.add v8\n  ret v9");
    assert_eq!(go(&load(0), 3), Outcome::Returned(vec![Val::i32(21)]));
    assert_eq!(go(&load(8), 2), Outcome::Returned(vec![Val::i32(14)]));
    assert_eq!(go(&load(1 << 20), 0), Outcome::Returned(vec![Val::i32(0)]));
    is_ub(go(&load(8), 3), "out-of-bounds");
    let store = "  v8 = maskstore v6, v7, v2 + 8 align 4";
    let store = &store.replace("v8 = ", "");
    let back = "\n  v9 = load.i32x4 v2 + 0 align 16\n  v10 = reduce.add v9\n  ret v10";
    assert_eq!(go(&format!("{store}{back}"), 0), Outcome::Returned(vec![Val::i32(28)]));
    assert_eq!(go(&format!("{store}{back}"), 2), Outcome::Returned(vec![Val::i32(15)]));
    is_ub(go(&format!("{store}{back}"), 3), "out-of-bounds");
    let null = "  v8 = inttoptr.ptr v0\n  v9 = maskload.i32x4 v7, v8 + 0 align 4\n  v10 = reduce.add v9\n  ret v10";
    assert_eq!(go(null, 0), Outcome::Returned(vec![Val::i32(0)]));
    is_ub(go(null, 1), "null");
    is_ub(go("  v8 = maskload.i32x4 v6, v2 + 0 align 4\n  v9 = reduce.add v8\n  ret v9", 1), "neither all ones nor zero");
    is_ub(go("  v8 = maskload.i32x4 v7, v2 + 4 align 16\n  v9 = reduce.add v8\n  ret v9", 1), "misaligned");
    assert_eq!(go("  v8 = maskload.i32x4 v7, v2 + 4 align 16\n  v9 = reduce.add v8\n  ret v9", 0), Outcome::Returned(vec![Val::i32(0)]));
}

#[test]
fn wide_vectors_of_64_bytes() {
    let r = expr("v0: i8", "i64", "v1 = splat.i8x64 v0; v2 = iconst.i8 -1; v3 = insert v1, v2, 63; v4 = movemask v3", &[Val::i8(1)]);
    assert_eq!(r[0].bits(), 1 << 63);
    let r = expr("v0: i32", "i32", "v1 = splat.i32x16 v0; v2 = reduce.add v1", &[Val::i32(5)]);
    assert_eq!(r[0], Val::i32(80));
}

#[test]
fn a_nan_that_is_read_in_part_is_told_apart() {
    let split = |body: &str| {
        let src = format!("func @f(v0: ptr) {{\nb0:\n v1 = fconst.f64 0x0\n v2 = fdiv v1, v1\n v3 = fconst.f64 0x3ff0000000000000\n{body}\n ret\n}}");
        let m = parse_module(&src).unwrap_or_else(|e| panic!("{e}\n{src}"));
        verify::module(&m).unwrap();
        diff::run(&m, m.find("f").unwrap(), &[0; 64], diff::FUZZ_LIMITS).split_nan
    };
    for (body, want) in [
        (" store v2, v0", false),
        (" store v2, v0\n v4 = load.f64 v0\n store v4, v0+8", false),
        (" store v2, v0\n v4 = load.f64x2 v0 align 8", false),
        (" store v3, v0\n v4 = load.i64 v0", false),
        (" store v2, v0\n store v3, v0\n v4 = load.i64 v0", false),
        (" store v2, v0\n v4 = load.i64 v0", true),
        (" store v2, v0\n v4 = load.i8 v0+7", true),
        (" store v2, v0\n v4 = load.i8 v0+8", false),
        (" store v2, v0\n v4 = load.f64 v0+4 align 4", true),
        (" store v2, v0\n store v3, v0+4 align 4", true),
        (" store v2, v0+4 align 4", true),
        (" store v2, v0\n v5 = addr v0 + 16\n v6 = iconst.i64 8\n memcopy v5, v0, v6 align 1\n v4 = load.f64 v5", false),
        (" store v2, v0\n v5 = addr v0 + 16\n v6 = iconst.i64 8\n memcopy v5, v0, v6 align 1\n v4 = load.i32 v5", true),
        (" store v2, v0\n v5 = addr v0 + 16\n v6 = iconst.i64 4\n memcopy v5, v0, v6 align 1", true),
    ] {
        assert_eq!(split(body), want, "{body}");
    }
}

#[test]
fn a_nan_whose_bits_are_read_is_not_compared_after_a_transformation() {
    let program = |body: &str| parse_module(&format!("func @f(v0: ptr) {{\nb0:\n v1 = fconst.f64 0x0\n v2 = fdiv v1, v1\n{body}\n v9 = uitofp.f64 v3\n store v9, v0+8\n ret\n}}")).unwrap();
    let case = |module: dream_ir::Module| fuzz::Case { entry: module.find("f").unwrap(), module, mem: vec![0; 64] };
    let other_sign = |_: &dream_ir::Module, _: dream_ir::FuncId, mem: &mut [u8]| {
        mem[8..16].copy_from_slice(&(0xfff8_0000_0000_0000u64 as f64).to_le_bytes());
        diff::Native::Returned(0)
    };
    let kept = program(" store v2, v0\n v3 = load.i64 v0\n v4 = iconst.i64 0\n store v4, v0");
    let forwarded = program(" v3 = bitcast.i64 v2");
    assert!(diff::check_native(&case(forwarded.clone()), &other_sign).is_err());
    assert_eq!(diff::check_natives_after(&case(kept), &|m| *m = forwarded.clone(), &[&other_sign]), Ok(()));
}

#[test]
fn a_comparison_is_undefined_only_if_the_undefined_bits_decide_it() {
    use dream_interp::sem::{cmp, cmp_undef};
    use dream_ir::Cc::*;
    const BITS: u32 = 3;
    let fillings = |known: u64, open: u64| (0..1 << BITS).filter(move |x| x & !open == known & !open);
    for cc in [Eq, Ne, Slt, Sle, Sgt, Sge, Ult, Ule, Ugt, Uge] {
        for case in 0..1u64 << (4 * BITS) {
            let part = |i: u32| case >> (i * BITS) & 7;
            let (a, ua, b, ub) = (part(0), part(1), part(2), part(3));
            let mut answers = fillings(a, ua).flat_map(|x| fillings(b, ub).map(move |y| cmp(cc, BITS, x, y)));
            let first = answers.next().unwrap();
            assert_eq!(cmp_undef(cc, BITS, a, ua, b, ub), answers.any(|r| r != first), "{cc:?} {a:03b}?{ua:03b} {b:03b}?{ub:03b}");
        }
    }
}

#[test]
fn bits_that_no_undefined_bit_reaches_are_known() {
    use dream_interp::sem::{bin, bin_undef, un, un_undef};
    use dream_ir::{BinOp, UnOp};
    let mut r = dream_interp::rng::Rng::new(7);
    let mut byte = || r.next() & r.next() & 0xff;
    let ty = Type::I8;
    let mut open_from = [0; 8];
    for _ in 0..30_000 {
        let (a, ua, b, ub) = (byte(), byte(), byte(), if byte() & 1 == 0 { 0 } else { byte() });
        let filled = |known: u64, open: u64, by: u64| known & !open | by & open;
        let tried: Vec<(u64, u64)> = (0..12).map(|_| (filled(a, ua, byte()), filled(b, ub, byte()))).collect();
        let known = !bin_undef(BinOp::Mul, ty, a, ua, b, ub);
        assert!(tried.iter().all(|(x, y)| (bin(BinOp::Mul, ty, *x, *y).unwrap() ^ bin(BinOp::Mul, ty, a, b).unwrap()) & known & 0xff == 0), "{a:08b}?{ua:08b} * {b:08b}?{ub:08b}");
        if known & 0xff != 0xff {
            open_from[known.trailing_ones() as usize] += 1;
        }
        for op in [BinOp::UMulHi, BinOp::UMin, BinOp::UMax, BinOp::SMin, BinOp::SMax] {
            let known = !bin_undef(op, ty, a, ua, b, ub);
            assert!(tried.iter().all(|(x, y)| (bin(op, ty, *x, *y).unwrap() ^ bin(op, ty, a, b).unwrap()) & known & 0xff == 0), "{op:?} {a:08b}?{ua:08b} {b:08b}?{ub:08b}");
        }
        for op in [UnOp::Popcnt, UnOp::Clz, UnOp::Ctz, UnOp::Neg, UnOp::Not, UnOp::Bitrev] {
            let known = !un_undef(op, ty, ua);
            assert!(tried.iter().all(|(x, _)| (un(op, ty, *x) ^ un(op, ty, a)) & known & 0xff == 0), "{op:?} {a:08b}?{ua:08b}");
        }
    }
    assert!(open_from.iter().all(|n| *n > 50), "{open_from:?}");
    assert_eq!(bin_undef(BinOp::Mul, Type::I64, 9, !0, 3 << 10, 0), !0 << 10);
    assert_eq!(bin_undef(BinOp::UMulHi, Type::I64, 5, 0, 9, 0xffff), 7);
    assert_eq!(un_undef(UnOp::Popcnt, Type::I64, 1), 127);
}

#[test]
fn what_an_exclusive_parameter_covers_does_not_come_from_a_readonly_one() {
    let src = |given: &str, body: &str, count: i64| {
        format!(
            "func @g(v0: ptr noalias{given}) {{\nb0:\n v1 = iconst.i64 {count}\n{body} ret\n}}\n\
             func @h(v0: ptr readonly deref 8) {{\nb0:\n call @g(v0)\n ret\n}}\n\
             func @f() {{\n slot s0 8 align 8\nb0:\n v0 = slotaddr s0+0\n v1 = iconst.i64 3\n store v1, v0 + 0 align 8\n call @h(v0)\n ret\n}}"
        )
    };
    is_ub(run(&src(" deref 8", "", 1), &[]), "comes from a readonly parameter");
    is_ub(run(&src("", " valid v0, v1 * 8\n", 1), &[]), "comes from a readonly parameter");
    assert_eq!(run(&src("", "", 1), &[]), Outcome::Returned(vec![]));
    assert_eq!(run(&src(" readonly deref 8", "", 1), &[]), Outcome::Returned(vec![]));
    assert_eq!(run(&src(" readonly", " valid v0, v1 * 8\n", 1), &[]), Outcome::Returned(vec![]));
}
