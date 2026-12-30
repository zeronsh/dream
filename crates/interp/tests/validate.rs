use dream_interp::diff::Campaign;
use dream_interp::explore::test_refinement;
use dream_interp::fuzz::mutate;
use dream_interp::validate::*;
use dream_ir::{FuncId, Function, Module, parse::parse_module, verify};

fn module(text: &str) -> Module {
    let m = parse_module(text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    verify::module(&m).unwrap_or_else(|e| panic!("{e}\n{text}"));
    m
}
fn both(before: &str, after: &str) -> (Module, Function, Function) {
    let callees = "declare @g(i64) -> i64 fails i64\ndeclare @h(ptr) -> i64\n";
    let (a, b) = (module(&format!("{before}\n{callees}")), module(&format!("{after}\n{callees}")));
    let f = |m: &Module| m.bodies[FuncId(0)].clone().unwrap();
    let (x, y) = (f(&a), f(&b));
    (a, x, y)
}
fn proven(before: &str, after: &str) {
    let (m, a, b) = both(before, after);
    if let Err(e) = prove(&m, &a, &b) {
        panic!("not proven: {e}\n{before}\n=>\n{after}");
    }
}
fn refuted(before: &str, after: &str) {
    let (m, a, b) = both(before, after);
    assert!(prove(&m, &a, &b).is_err(), "a wrong transformation was proven\n{before}\n=>\n{after}");
}

const SUM: &str = "func @f(v0: ptr, v1: i64) -> i64 {
b0:
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jump b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = cmp.slt v4, v1
  br v6, b2, b3
b2:
  v7 = addr v0 + v4 * 8 + 0
  v8 = load.i64 v7 + 0 align 8
  v9 = add v5, v8
  v10 = add v4, v3
  jump b1(v10, v9)
b3:
  ret v5
}";

#[test]
fn rotated_loops() {
    let rotated = |start: &str| {
        format!(
            "func @f(v0: ptr, v1: i64) -> i64 {{
b0:
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v11 = iconst.i64 {start}
  v6 = cmp.sgt v1, v2
  br v6, b2(v2, v11), b3(v2)
b2(v4: i64, v5: i64):
  v7 = addr v0 + v4 * 8 + 0
  v8 = load.i64 v7 + 0 align 8
  v9 = add v8, v5
  v10 = add v4, v3
  v12 = cmp.eq v10, v1
  br v12, b3(v9), b2(v10, v9)
b3(v13: i64):
  ret v13
}}"
        )
    };
    proven(SUM, &rotated("0"));
    refuted(SUM, &rotated("1"));
}

#[test]
fn peeled_loops() {
    proven(
        SUM,
        "func @f(v0: ptr, v1: i64) -> i64 {
b0:
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v6 = cmp.slt v2, v1
  br v6, b1, b4(v2)
b1:
  v7 = load.i64 v0 + 0 align 8
  jump b2(v3, v7)
b2(v4: i64, v5: i64):
  v8 = cmp.slt v4, v1
  br v8, b3, b4(v5)
b3:
  v9 = addr v0 + v4 * 8 + 0
  v10 = load.i64 v9 + 0 align 8
  v11 = add v5, v10
  v12 = add v4, v3
  jump b2(v12, v11)
b4(v13: i64):
  ret v13
}",
    );
}

#[test]
fn strength_reduced_loops() {
    let reduced = |step: u32| {
        format!(
            "func @f(v0: ptr, v1: i64) -> i64 {{
b0:
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jump b1(v2, v2, v0)
b1(v4: i64, v5: i64, v7: ptr):
  v6 = cmp.slt v4, v1
  br v6, b2, b3
b2:
  v8 = load.i64 v7 + 0 align 8
  v9 = add v5, v8
  v10 = add v4, v3
  v11 = addr v7 + {step}
  jump b1(v10, v9, v11)
b3:
  ret v5
}}"
        )
    };
    proven(SUM, &reduced(8));
    refuted(SUM, &reduced(4));
}

#[test]
fn fully_unrolled_loops() {
    let before = "func @f(v0: ptr noalias) -> i64 {
b0:
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 3
  jump b1(v1, v1)
b1(v4: i64, v5: i64):
  v6 = addr v0 + v4 * 8 + 0
  v7 = load.i64 v6 + 0 align 8
  v8 = add v5, v7
  store v8, v6 + 0 align 8
  v9 = add v4, v2
  v10 = cmp.ult v9, v3
  br v10, b1(v9, v8), b2
b2:
  ret v8
}";
    let after = |last: u32| {
        format!(
            "func @f(v0: ptr noalias) -> i64 {{
b0:
  v1 = load.i64 v0 + 0 align 8
  v2 = load.i64 v0 + 8 align 8
  v3 = add v1, v2
  v4 = load.i64 v0 + 16 align 8
  v5 = add v4, v3
  store v5, v0 + {last} align 8
  store v3, v0 + 8 align 8
  ret v5
}}"
        )
    };
    proven(before, &after(16));
    refuted(before, &after(24));
}

const COUNTER: &str = "func @f(v0: ptr noalias nonnull deref 8 align 8, v1: ptr, v2: i64) -> i64 {
  slot s0 8 align 8
b0:
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = slotaddr s0+0
  store v3, v5 + 0 align 8
  jump b1(v3)
b1(v6: i64):
  v7 = cmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = load.i64 v0 + 0 align 8
  v9 = load.i64 v5 + 0 align 8
  v10 = mul v8, v6
  v11 = add v9, v10
  store v11, v5 + 0 align 8
  v12 = addr v1 + v6 * 8 + 0
  store v11, v12 + 0 align 8
  v13 = add v6, v4
  jump b1(v13)
b3:
  v14 = load.i64 v5 + 0 align 8
  ret v14
}";
const HOISTED: &str = "func @f(v0: ptr noalias nonnull deref 8 align 8, v1: ptr, v2: i64) -> i64 {
b0:
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v8 = load.i64 v0 + 0 align 8
  jump b1(v3, v3)
b1(v6: i64, v9: i64):
  v7 = cmp.ult v6, v2
  br v7, b2, b3
b2:
  v10 = mul v6, v8
  v11 = add v9, v10
  v12 = addr v1 + v6 * 8 + 0
  store v11, v12 + 0 align 8
  v13 = add v6, v4
  jump b1(v13, v11)
b3:
  ret v9
}";

#[test]
fn promotion_and_hoisting() {
    proven(COUNTER, HOISTED);
    let aliased = |s: &str| s.replace("noalias ", "");
    refuted(&aliased(COUNTER), &aliased(HOISTED));
    let unknown = |s: &str| s.replace("nonnull deref 8 align 8", "");
    refuted(&unknown(COUNTER), &unknown(HOISTED));
}

#[test]
fn stores_sunk_out_of_loops() {
    let before = "func @f(v0: ptr noalias, v1: i64) {
b0:
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = load.i64 v0 + 0 align 8
  store v4, v0 + 0 align 8
  jump b1(v2)
b1(v5: i64):
  v6 = load.i64 v0 + 0 align 8
  v7 = add v6, v5
  store v7, v0 + 0 align 8
  v8 = add v5, v3
  v9 = cmp.ult v8, v1
  br v9, b1(v8), b2
b2:
  ret
}";
    let after = |stored: &str| {
        format!(
            "func @f(v0: ptr noalias, v1: i64) {{
b0:
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = load.i64 v0 + 0 align 8
  jump b1(v2, v4)
b1(v5: i64, v6: i64):
  v7 = add v6, v5
  v8 = add v5, v3
  v9 = cmp.ult v8, v1
  br v9, b1(v8, v7), b2
b2:
  store {stored}, v0 + 0 align 8
  ret
}}"
        )
    };
    proven(before, &after("v7"));
    refuted(before, &after("v6"));
}

fn body(text: &str) -> String {
    format!("func @f(v0: i64, v1: i64, v2: ptr, v3: ptr, v4: i32) -> i64 {{\nb0:\n{text}\n}}")
}
fn holds(before: &str, after: &str) {
    proven(&body(before), &body(after));
}
fn fails(before: &str, after: &str) {
    refuted(&body(before), &body(after));
}

#[test]
fn division_by_constants() {
    let before = "  v5 = iconst.i64 28\n  v6 = udiv v0, v5\n  ret v6";
    let after = |m: &str| format!("  v5 = iconst.i64 2\n  v6 = lshr v0, v5\n  v7 = iconst.i64 {m}\n  v8 = umulhi v6, v7\n  v9 = iconst.i64 1\n  v10 = lshr v8, v9\n  ret v10");
    holds(before, &after("5270498306774157605"));
    fails(before, &after("5270498306774157604"));
    let before = "  v5 = iconst.i32 -7\n  v6 = srem v4, v5\n  v7 = sext.i64 v6\n  ret v7";
    let after = |s: u32| {
        format!(
            "  v5 = sext.i64 v4\n  v6 = iconst.i64 2454267027\n  v7 = mul v5, v6\n  v8 = iconst.i64 34\n  v9 = ashr v7, v8\n  v10 = iconst.i64 {s}\n  v11 = lshr v5, v10
  v12 = add v9, v11\n  v13 = trunc.i32 v12\n  v14 = iconst.i32 7\n  v15 = mul v13, v14\n  v16 = sub v4, v15\n  v17 = sext.i64 v16\n  ret v17"
        )
    };
    holds(before, &after(63));
    fails(before, &after(62));
}

#[test]
fn undefined_behaviour_is_not_introduced() {
    let guarded = "  v5 = iconst.i64 0\n  v6 = cmp.ne v1, v5\n  br v6, b1, b2(v5)\nb1:\n  v7 = udiv v0, v1\n  jump b2(v7)\nb2(v8: i64):\n  ret v8";
    let hoisted = "  v5 = iconst.i64 0\n  v6 = cmp.ne v1, v5\n  v7 = udiv v0, v1\n  v8 = select v6, v7, v5\n  ret v8";
    fails(guarded, hoisted);
    holds(hoisted, guarded);
    let load = "  v5 = iconst.i64 0\n  v6 = cmp.ne v1, v5\n  br v6, b1, b2(v5)\nb1:\n  v7 = load.i64 v2 + 0 align 8\n  jump b2(v7)\nb2(v8: i64):\n  ret v8";
    let early = "  v5 = iconst.i64 0\n  v6 = cmp.ne v1, v5\n  v7 = load.i64 v2 + 0 align 8\n  v8 = select v6, v7, v5\n  ret v8";
    fails(load, early);
    holds(early, load);
    fails("  v5 = load.i64 v2 + 0 align 4\n  ret v5", "  v5 = load.i64 v2 + 0 align 8\n  ret v5");
}

#[test]
fn traps_and_calls_stay_in_order() {
    let check = |a: &str, b: &str| format!("  v5 = cmp.ult v0, v1\n{a}\n{b}\n  ret v0");
    let (trap, call, store) = ("  check.bounds v5", "  v6 = call @h(v2)", "  store v0, v3 + 0 align 8");
    fails(&check(trap, call), &check(call, trap));
    fails(&check(call, trap), &check(trap, call));
    holds(&check(store, trap), &check(trap, store));
    fails(&check(trap, store), &check(store, trap));
    fails(&check(call, store), &check(store, call));
    fails(&check(trap, ""), &check("", ""));
    fails(&check(trap, ""), &check("  check.assert v5", ""));
}

#[test]
fn memory() {
    let two = |p: &str, q: &str| format!("  store v0, {p} align 8\n  store v1, {q} align 8\n  ret v0");
    let flipped = |p: &str, q: &str| format!("  store v1, {q} align 8\n  store v0, {p} align 8\n  ret v0");
    holds(&two("v2 + 0", "v2 + 8"), &flipped("v2 + 0", "v2 + 8"));
    fails(&two("v2 + 0", "v3 + 0"), &flipped("v2 + 0", "v3 + 0"));
    fails(&two("v2 + 0", "v2 + 4"), &flipped("v2 + 0", "v2 + 4"));
    holds(&two("v2 + 0", "v2 + 0"), "  store v1, v2 + 0 align 8\n  ret v0");
    fails(&two("v2 + 0", "v2 + 0"), "  store v0, v2 + 0 align 8\n  ret v0");
    holds(
        "  store v0, v2 + 0 align 8\n  v5 = load.i32 v2 + 4 align 4\n  v6 = zext.i64 v5\n  ret v6",
        "  store v0, v2 + 0 align 8\n  v5 = iconst.i64 32\n  v6 = lshr v0, v5\n  ret v6",
    );
    holds(
        "  store v0, v2 + 0 align 8\n  store v1, v2 + 8 align 8\n  ret v0",
        "  v5 = splat.i64x2 v0\n  v6 = insert v5, v1, 1\n  store v6, v2 + 0 align 8\n  ret v0",
    );
}

#[test]
fn volatile_access_to_locals() {
    let f = |v: i64, how: &str| {
        format!("func @f(v0: i64) -> i64 {{\n  slot s0 8 align 8\nb0:\n  v1 = slotaddr s0+0\n  v2 = iconst.i64 {v}\n  store v2, v1 + 0 align 8{how}\n  v3 = load.i64 v1 + 0 align 8{how}\n  ret v3\n}}")
    };
    for how in ["", " volatile"] {
        proven(&f(1, how), &f(1, how));
        refuted(&f(1, how), &f(2, how));
    }
}

#[test]
fn locals_changed_in_loops_and_read_afterwards() {
    let f = |v: i64, at: &str| {
        format!(
            "func @f(v0: i64) -> i64 {{
  slot s0 64 align 8
b0:
  v1 = slotaddr s0+0
  v2 = iconst.i8 1
  v3 = iconst.i64 64
  memset v1, v2, v3 align 8
  v4 = iconst.i64 0
  jump b1(v4, v1)
b1(v5: i64, v6: ptr):
  v7 = cmp.ult v5, v0
  br v7, b2, b3
b2:
  v8 = iconst.i8 {v}
  v9 = iconst.i64 7
  v10 = and v5, v9
  memset v1, v8, v10 align 1
  v11 = iconst.i64 1
  v12 = add v5, v11
  jump b1(v12, v6)
b3:
  v13 = load.i64 {at} align 8
  ret v13
}}"
        )
    };
    for at in ["v1 + 0", "v6 + 0"] {
        proven(&f(1, at), &f(1, at));
        refuted(&f(1, at), &f(2, at));
    }
}

#[test]
fn proofs_are_not_reused_where_their_facts_do_not_hold() {
    let f = |v: &str| {
        format!(
            "func @f(v0: i64, v1: i16) -> i16 {{
b0:
  v2 = iconst.i64 -9223372036854775808
  v3 = cmp.ule v2, v0
  br v3, b1, b2
b1:
  v4 = blackbox v0
  v5 = iconst.i64 {v}
  jump b3(v5)
b2:
  jump b3(v0)
b3(v6: i64):
  v7, v8 = ovf.smul v6, v0
  br v8, b4, b5
b4:
  v9 = iconst.i16 0
  ret v9
b5:
  ret v1
}}"
        )
    };
    proven(&f("0"), &f("0"));
    refuted(&f("0"), &f("9223372036854775807"));
}

#[test]
fn enormous_valid_ranges() {
    fails("  v5 = iconst.i64 8\n  valid v2, v5\n  ret v0", "  v5 = iconst.i64 -1\n  valid v2, v5\n  ret v0");
    fails("  ret v0", "  v5 = iconst.i64 -1\n  valid v2, v5\n  ret v0");
}

#[test]
fn values() {
    holds("  v5 = cmp.slt v0, v1\n  v6 = select v5, v0, v1\n  ret v6", "  v5 = smin v1, v0\n  ret v5");
    fails("  v5 = cmp.slt v0, v1\n  v6 = select v5, v0, v1\n  ret v6", "  v5 = umin v1, v0\n  ret v5");
    holds("  v5 = xor v0, v1\n  v6 = and v0, v1\n  v7 = iconst.i64 1\n  v8 = shl v6, v7\n  v9 = add v5, v8\n  ret v9", "  v5 = add v0, v1\n  ret v5");
    holds("  v5 = bitcast.f64 v0\n  v6 = bitcast.f64 v1\n  v7 = fadd v5, v6\n  v8 = bitcast.i64 v7\n  ret v8", "  v5 = bitcast.f64 v0\n  v6 = bitcast.f64 v1\n  v7 = fadd v6, v5\n  v8 = bitcast.i64 v7\n  ret v8");
    fails("  v5 = bitcast.f64 v0\n  v6 = fconst.f64 0x0\n  v7 = fadd v5, v6\n  v8 = bitcast.i64 v7\n  ret v8", "  ret v0");
}

#[test]
fn unchanged_functions_are_proven_and_mutants_are_not() {
    let c = Campaign::new(0, 60);
    let (mut all, mut fine) = (0, 0);
    for seed in 0..60 {
        let k = c.case(seed);
        let mut m = k.module.clone();
        mutate(seed, &mut m);
        for (id, f) in k.module.bodies.iter_enumerated() {
            let (f, g) = (f.as_ref().unwrap(), m.bodies[id].as_ref().unwrap());
            all += 1;
            fine += (validate(&k.module, id, f, f) == Verdict::Proven) as u32;
            if verify::function(&k.module, g).is_ok() && prove(&k.module, f, g).is_ok() {
                assert!(!matches!(test(&k.module, id, f, g), Verdict::Failed(_)), "seed {seed} {id}");
            }
        }
    }
    assert!(fine * 100 >= all * 96, "only {fine} of {all} unchanged functions were proven");
}

#[test]
fn wrong_functions_that_were_once_proven() {
    let read = |seed: u64, side: &str| module(&std::fs::read_to_string(format!("{}/tests/unsound/{seed}.{side}.ir", env!("CARGO_MANIFEST_DIR"))).unwrap());
    let mut wrong = 0;
    for seed in [2485, 3891, 11420, 13453, 100435, 103728, 104481, 106953, 4320002652] {
        let (a, b) = (read(seed, "before"), read(seed, "after"));
        for (id, f) in a.bodies.iter_enumerated() {
            let (Some(f), Some(g)) = (f.as_ref(), b.bodies[id].as_ref()) else { continue };
            if let Err(e) = test_refinement(&a, id, f, g, seed, 60) {
                wrong += 1;
                assert!(prove(&a, f, g).is_err(), "seed {seed} {id}: {e}");
            }
        }
    }
    assert!(wrong >= 9, "{wrong}");
}

#[test]
fn bytes_only_the_new_function_leaves_undefined() {
    let f = |c: &str| {
        format!(
            "func @f(v0: ptr nonnull unshared deref 32 align 8, v1: i64) -> i64 {{
  slot s0 8 align 8
b0:
  v2 = slotaddr s0+0
  v3 = iconst.i16 -32768
  {c}
  v4 = iconst.i64 0
  jump b1(v4)
b1(v5: i64):
  v6 = cmp.ult v5, v1
  br v6, b2, b3
b2:
  v7 = load.i16 v2 + 0 align 2
  store v7, v0 + 22 align 2
  v8 = iconst.i64 3
  v9 = add v5, v8
  jump b1(v9)
b3:
  ret v5
}}"
        )
    };
    let store = f("store v3, v2 + 0 align 2");
    refuted(&store, &f(""));
    proven(&f(""), &store);
    proven(&store, &store);
}

#[test]
fn bits_of_a_nan_that_is_computed() {
    let f = |a: &str, result: &str| {
        format!(
            "func @f(v0: f32) -> i32 {{
b0:
  v1 = fconst.f32 0x80000000 ; -0
  v2 = fdiv {a}, {a}
  v3 = fconst.f32 0x7fc00000 ; NaN
  v4 = fcmp.uno v2, v2
  v5 = select v4, v3, v2
  v6 = bitcast.i32 {result}
  ret v6
}}"
        )
    };
    for a in ["v0", "v1"] {
        refuted(&f(a, "v5"), &f(a, "v2"));
        proven(&f(a, "v2"), &f(a, "v2"));
        proven(&f(a, "v5"), &f(a, "v5"));
    }
    proven(&f("v1", "v5"), &f("v1", "v3"));
}

#[test]
fn values_that_are_used_many_times_take_no_longer() {
    let mut chain = String::new();
    let mut last = 1;
    for k in 0..60 {
        let v = 100 + 10 * k;
        chain += &format!("  v{} = iconst.i64 {}\n  v{} = cmp.eq v0, v{v}\n", v, k + 3, v + 1);
        chain += &format!("  v{} = lshr v{last}, v2\n  v{} = select v{}, v{last}, v{}\n", v + 2, v + 3, v + 1, v + 2);
        chain += &format!("  v{} = trunc.i16 v{}\n  v{} = zext.i64 v{}\n  v{} = add v{}, v{}\n", v + 4, v + 3, v + 5, v + 4, v + 6, v + 5, v + 3);
        last = v + 6;
    }
    let mut wide = String::new();
    for k in 0..12 {
        let v = 1000 + 100 * k;
        for j in 0..20 {
            wide += &format!("  v{} = iconst.i64 {}\n  v{} = xor v{last}, v{}\n", v + 3 * j, 2 * j + 3, v + 3 * j + 1, v + 3 * j);
            wide += &format!("  v{} = {}\n", v + 3 * j + 2, if j == 0 { format!("add v{}, v2", v + 1) } else { format!("add v{}, v{}", v + 3 * j - 1, v + 3 * j + 1) });
        }
        last = v + 59;
    }
    let text = format!("func @main(v0: i64, v1: i64) -> i64 {{\nb0:\n  v2 = iconst.i64 1\n{chain}{wide}  v5000 = add v{last}, v2\n  ret v5000\n}}\n");
    let (m, a, b) = both(&text, &text.replace("add v2159, v2\n  ret", "sub v2159, v2\n  ret"));
    assert!(prove(&m, &a, &a).is_ok());
    let why = prove(&m, &a, &b).unwrap_err();
    assert!(why.len() < 100_000, "{} bytes", why.len());
}

#[test]
fn verdicts_and_reports() {
    let (m, a, b) = both(SUM, &SUM.replace("add v5, v8", "sub v5, v8"));
    let r = Report::default();
    assert!(r.check(&m, FuncId(0), "good", &a, &a).is_ok());
    assert!(r.check(&m, FuncId(0), "bad", &a, &b).is_err());
    let p = r.passes();
    assert_eq!((p["good"].proven, p["bad"].failed), (1, 1));
}

#[test]
fn reading_the_cycle_counter_gives_both_sides_the_same_number() {
    let before = "func @f(v0: ptr) -> i64 {
b0:
  v1 = cyclecount
  v2 = iconst.i64 1
  v3 = add v1, v2
  v4 = add v3, v2
  v5 = cyclecount
  v6 = sub v5, v1
  store v6, v0 + 0 align 8
  ret v4
}";
    let after = "func @f(v0: ptr) -> i64 {
b0:
  v1 = cyclecount
  v2 = iconst.i64 2
  v4 = add v1, v2
  v5 = cyclecount
  v6 = sub v5, v1
  store v6, v0 + 0 align 8
  ret v4
}";
    let (m, a, b) = both(before, after);
    assert_eq!(test_refinement(&m, FuncId(0), &a, &b, 1, 60), Ok(60));
}

#[test]
fn what_is_computed_from_undefined_bytes_is_no_value() {
    let reads = |filled: u32| {
        format!(
            "func @f() -> i64 {{
  slot s0 32 align 8
b0:
  v0 = slotaddr s0+0
  v1 = iconst.i64 {filled}
  v2 = iconst.i8 0
  memset v0, v2, v1 align 8
  v3 = load.i64 v0 + 24 align 8
  v4 = sub v3, v3
  v5, v6 = mulwide.u v4, v4
  ret v6
}}"
        )
    };
    proven(&reads(32), &reads(32));
    proven(&reads(32), "func @f() -> i64 {\nb0:\n  v0 = iconst.i64 0\n  ret v0\n}");
    refuted(&reads(32), &reads(1));
}

#[test]
fn what_must_be_defined_or_true_is_so_in_the_new_function_too() {
    let divides = |at: u32| format!("func @f(v0: i64) -> i64 {{\n  slot s0 16 align 8\nb0:\n  v1 = slotaddr s0+0\n  store v0, v1 + 8 align 8\n  v2 = load.i64 v1 + {at} align 8\n  v3 = iconst.i64 1\n  v4 = or v2, v3\n  v5 = udiv v0, v4\n  v6 = xor v5, v5\n  ret v6\n}}");
    proven(&divides(8), &divides(8));
    refuted(&divides(8), &divides(0));
    let subtracts = |at: u32| format!("func @f(v0: i64) -> i64 {{\n  slot s0 16 align 8\nb0:\n  v1 = slotaddr s0+0\n  store v0, v1 + 8 align 8\n  v2 = load.i64 v1 + {at} align 8\n  v3 = ck.usub v2, v2\n  v4 = xor v3, v3\n  ret v4\n}}");
    proven(&subtracts(8), &subtracts(8));
    refuted(&subtracts(8), &subtracts(0));
    let asks = |at: u32| format!("func @f(v0: ptr nonnull deref 16 align 8) -> i64 {{\nb0:\n  v1 = iconst.i64 1\n  store v1, v0 + 0 align 8\n  v2 = load.b1 v0 + {at} align 1\n  v3 = xor v2, v2\n  v4 = zext.i64 v3\n  ret v4\n}}");
    proven(&asks(0), &asks(0));
    refuted(&asks(0), &asks(8));
}

fn altered(before: &str, from: &str, to: &str) -> String {
    assert_eq!(before.matches(from).count(), 1, "{from}");
    before.replace(from, to)
}

#[test]
fn an_equal_address_is_not_the_same_object() {
    let f = "func @f(v0: ptr noalias, v1: ptr) -> i64 {
b0:
  v2 = addr v0 + 64
  v3 = cmp.eq v1, v2
  v4 = iconst.i64 7
  v5 = iconst.i64 0
  br v3, b1, b2
b1:
  store v4, v1 + 0 align 8
  jump b2
b2:
  ret v5
}";
    proven(f, f);
    refuted(f, &altered(f, "store v4, v1", "store v4, v2"));
}

#[test]
fn a_number_made_a_pointer_may_reach_any_object() {
    let f = "func @f(v0: i64, v1: i64) -> i64 {
  slot s0 64 align 8
  slot s1 64 align 8
b0:
  v2 = slotaddr s0+0
  v3 = slotaddr s1+0
  v4 = ptrtoint.i64 v2
  v5 = ptrtoint.i64 v3
  v6 = add v4, v0
  v7 = inttoptr.ptr v6
  store v1, v3 + 0 align 8
  store v5, v7 + 0 align 8
  v8 = load.i64 v3 + 0 align 8
  ret v8
}";
    proven(f, f);
    refuted(f, &altered(f, "ret v8", "ret v1"));
    let near = altered(f, "add v4, v0", "add v4, v9").replace("  v6 =", "  v9 = iconst.i64 8\n  v6 =");
    proven(&near, &altered(&near, "ret v8", "ret v1"));
}

#[test]
fn what_a_copy_still_reads_was_written() {
    let f = "func @f(v0: ptr noalias, v1: i64, v2: i64) {
  slot s0 64 align 8
b0:
  v3 = slotaddr s0+0
  v4 = iconst.i64 9
  store v4, v3 + 0 align 8
  store v4, v3 + 8 align 8
  memcopy v0, v3, v1 align 8
  ret
}";
    proven(f, f);
    let called = altered(f, "  memcopy v0", "  v5 = call @h(v0)\n  memcopy v0");
    let moved = altered(&called, "memcopy v0", "memmove v0");
    let told = altered(&called, "v5 = call @h(v0)\n  memcopy v0, v3, v1 align 8", "memcopy v0, v3, v1 align 8\n  v5 = call @h(v0)");
    for f in [f, &called, &moved, &told] {
        proven(f, f);
        refuted(f, &altered(f, "store v4, v3 + 8", "store v2, v3 + 8"));
        refuted(f, &altered(f, "  store v4, v3 + 8 align 8\n", ""));
    }
    let unread = altered(&called, "slot s0 64 align 8", "slot s0 64 align 8\n  slot s1 8 align 8").replace("  store v4, v3 + 0", "  v6 = slotaddr s1+0\n  store v4, v6 + 0 align 8\n  store v4, v3 + 0");
    proven(&unread, &altered(&unread, "store v4, v6", "store v2, v6"));
}

#[test]
fn a_select_of_lanes_needs_whole_lanes() {
    let f = "func @f(v0: i32x4, v1: i32x4, v2: i32x4) -> i32x4 {
b0:
  v3 = cmp.slt v0, v1
  v4 = select v3, v1, v2
  ret v4
}";
    proven(f, f);
    refuted(f, &altered(f, "select v3, v1, v2", "select v0, v1, v2"));
    let same = altered(f, "select v3, v1, v2", "and v0, v0");
    refuted(&same, &altered(&same, "and v0, v0", "select v0, v0, v0"));
}

#[test]
fn a_division_is_checked_lane_by_lane() {
    let f = "func @f(v0: i32x4, v1: i32) -> i32x4 {
b0:
  v2 = vconst.i32x4 x01000000020000000300000004000000
  v3 = vconst.i32x4 x01000000000000000300000004000000
  v4 = vconst.i32x4 x01000000ffffffff0300000004000000
  v5 = splat.i32x4 v1
  v6 = sdiv v0, v2
  ret v6
}";
    proven(f, f);
    refuted(f, &altered(f, "sdiv v0, v2", "sdiv v0, v3"));
    refuted(f, &altered(f, "sdiv v0, v2", "sdiv v0, v4"));
    let unsigned = altered(f, "sdiv v0, v2", "udiv v0, v4");
    proven(&unsigned, &unsigned);
    let by = altered(f, "sdiv v0, v2", "udiv v0, v5");
    proven(&by, &by);
    refuted(&by, &altered(&by, "udiv v0, v5", "udiv v0, v3"));
}

#[test]
fn a_tail_call_ends_the_slots() {
    let f = |end: &str| {
        format!(
            "func @f(v0: i64) -> i64 {{
  slot s0 8 align 8
b0:
  v1 = slotaddr s0+0
  store v0, v1 + 0 align 8
{end}
}}"
        )
    };
    let (call, tail) = (f("  v2 = call.i64 @h(v1)\n  ret v2"), f("  tailcall @h(v1)"));
    proven(&call, &call);
    refuted(&call, &tail);
}

#[test]
fn an_access_claims_no_more_than_it_did() {
    let f = "func @f(v0: ptr, v1: ptr, v2: i64) -> i64 {
  alias a0 domain 0 class 0
  alias a1 domain 0 class 1
b0:
  v3 = iconst.i64 0
  v4 = cmp.eq v2, v3
  br v4, b1, b2
b1:
  store v2, v0 + 0 align 8 alias a0
  v5 = load.i64 v1 + 0 align 8 alias a1
  ret v5
b2:
  store v2, v0 + 0 align 8
  v6 = load.i64 v1 + 0 align 8
  ret v6
}";
    proven(f, f);
    refuted(f, &altered(f, "v6 = load.i64 v1 + 0 align 8", "v6 = load.i64 v1 + 0 align 8 alias a1"));
    let early = altered(f, "b2:\n  store v2, v0 + 0 align 8\n  v6 = load.i64 v1 + 0 align 8", "b2:\n  v6 = load.i64 v1 + 0 align 8\n  store v2, v0 + 0 align 8");
    refuted(f, &early);
    let ahead = "func @f(v0: ptr) -> i64 {
b0:
  v1 = load.i64 v0 + 0 align 8 ahead
  ret v1
}";
    proven(ahead, ahead);
    let made = altered(ahead, " ahead", "");
    refuted(ahead, &made);
    proven(&made, ahead);
}

#[test]
fn the_new_function_demands_no_more() {
    let f = "func @f(v0: ptr noalias deref 8 align 8) -> i64 {
b0:
  v1 = load.i64 v0 + 0 align 8
  ret v1
}";
    let less = altered(f, " noalias deref 8 align 8", "");
    proven(f, &less);
    refuted(&less, f);
}

#[test]
fn a_byte_carried_through_a_loop_is_not_a_truth_by_itself() {
    let f = "func @f(v0: i64) -> i8 {
  slot s0 24 align 8
b0:
  v1 = slotaddr s0+0
  v2 = iconst.b1 0
  store v2, v1 + 0 align 1
  v3 = iconst.i64 6
  store v3, v1 + 8 align 8
  v4 = iconst.i64 0
  jump b1(v4)
b1(v5: i64):
  v6 = cmp.ult v5, v0
  br v6, b2, b3
b2:
  v7 = iconst.i64 1
  v8 = add v5, v7
  store v8, v1 + 16 align 8
  jump b1(v8)
b3:
  v9 = load.b1 v1 + 0 align 1
  v10 = iconst.i8 4
  ret v10
}";
    proven(f, f);
    refuted(f, &altered(f, "store v3, v1 + 8", "store v3, v1 + 0"));
    refuted(f, &altered(f, "store v8, v1 + 16", "store v8, v1 + 0"));
    let promoted = altered(f, "v9 = load.b1 v1 + 0 align 1", "v9 = iconst.b1 0");
    proven(f, &promoted);
    let flips = altered(f, "  jump b1(v8)", "  v11 = load.b1 v1 + 0 align 1\n  v12 = not v11\n  store v12, v1 + 0 align 1\n  jump b1(v8)");
    let flips = altered(&flips, "v10 = iconst.i8 4", "v10 = zext.i8 v9");
    proven(&flips, &flips);
    let held = altered(&flips, "jump b1(v4)", "jump b1(v4, v2)").replace("b1(v5: i64)", "b1(v5: i64, v13: b1)").replace("v11 = load.b1 v1 + 0 align 1", "v11 = or v13, v2").replace("jump b1(v8)", "jump b1(v8, v12)").replace("zext.i8 v9", "zext.i8 v13");
    proven(&flips, &held);
}

#[test]
fn every_lane_of_truths_read_is_one() {
    let f = "func @f(v0: ptr deref 8, v1: i8) -> i8 {
b0:
  v2 = load.b1x4 v0 + 0 align 1
  ret v1
}";
    let g = "func @f(v0: ptr deref 8, v1: i8) -> i8 {
b0:
  ret v1
}";
    proven(f, f);
    proven(f, g);
    refuted(g, f);
    refuted(f, &altered(f, "load.b1x4 v0 + 0", "load.b1x4 v0 + 1"));
    proven(f, &altered(f, "load.b1x4 v0 + 0", "load.b1 v0 + 3"));
}

#[test]
fn each_use_of_what_was_never_written_is_undefined_by_itself() {
    let f = "func @f(v0: ptr deref 16, v1: i64) -> i32 {
  slot s0 16 align 8
b0:
  v2 = slotaddr s0+0
  v3 = iconst.i64 16
  memcopy v2, v0, v3 align 1
  v4 = iconst.i64 7
  v5 = memeq v0, v2, v4
  v6 = zext.i32 v5
  v7 = andnot v6, v6
  ret v7
}";
    proven(f, f);
    let none = altered(f, "andnot v6, v6", "iconst.i32 0");
    proven(f, &none);
    proven(&none, f);
    refuted(&none, &altered(f, "v3 = iconst.i64 16", "v3 = iconst.i64 6"));
    let g = "func @f(v0: i64, v1: i64) -> i64 {
  slot s0 16 align 8
b0:
  v2 = slotaddr s0+0
  store v0, v2 + 0 align 8
  v3 = load.i64 v2 + 0 align 8
  v4 = cmp.ult v3, v1
  v5 = zext.i64 v4
  v6 = sub v5, v5
  ret v6
}";
    proven(g, g);
    let none = altered(g, "sub v5, v5", "iconst.i64 0");
    proven(&none, g);
    refuted(&none, &altered(g, "store v0, v2 + 0", "store v0, v2 + 8"));
}

#[test]
fn what_is_needed_twice_is_compared_once() {
    let chain = |first: &str| {
        let mut text = format!("func @f(v0: i64, v1: i64) -> i64 {{\nb0:\n  v2 = iconst.i64 7\n  v3 = iconst.i64 12345\n{first}");
        for k in (10..124).step_by(3) {
            text += &format!("  v{} = rotl v{}, v2\n  v{} = add v{}, v3\n  v{} = xor v{}, v{}\n", k, k - 1, k + 1, k - 1, k + 2, k, k + 1);
        }
        text + "  ret v123\n}"
    };
    let plain = chain("  v7 = and v0, v1\n  v8 = and v0, v2\n  v9 = or v7, v8\n");
    proven(&plain, &chain("  v7 = or v1, v2\n  v9 = and v0, v7\n"));
    refuted(&plain, &chain("  v7 = or v1, v3\n  v9 = and v0, v7\n"));
}

#[test]
fn a_product_that_is_too_large_is_seen_in_its_upper_half() {
    let whole = "  v5, v6 = ovf.umul v0, v1\n  v7 = zext.i64 v6\n  v8 = xor v5, v7\n  ret v8";
    let upper = |op: &str, against: u64| format!("  v5 = mul v0, v1\n  v6 = {op} v0, v1\n  v7 = iconst.i64 {against}\n  v8 = cmp.ne v6, v7\n  v9 = zext.i64 v8\n  v10 = xor v5, v9\n  ret v10");
    holds(whole, &upper("umulhi", 0));
    fails(whole, &upper("umulhi", 1));
    fails(whole, &upper("smulhi", 0));
    let half = "  v5 = trunc.i32 v0\n  v6, v7 = ovf.umul v4, v5\n  v8 = zext.i64 v6\n  v9 = zext.i64 v7\n  v10 = sub v8, v9\n  ret v10";
    let wide = |cast: &str, shift: u32| {
        format!(
            "  v5 = trunc.i32 v0\n  v6 = {cast}.i64 v4\n  v7 = {cast}.i64 v5\n  v8 = mul v6, v7\n  v9 = trunc.i32 v8\n  v10 = zext.i64 v9\n  v11 = iconst.i64 {shift}\n  v12 = lshr v8, v11
  v13 = iconst.i64 0\n  v14 = cmp.ne v12, v13\n  v15 = zext.i64 v14\n  v16 = sub v10, v15\n  ret v16"
        )
    };
    holds(half, &wide("zext", 32));
    fails(half, &wide("zext", 31));
    fails(half, &wide("zext", 33));
    fails(half, &wide("sext", 32));
}

#[test]
fn a_masked_number_is_the_same_in_every_width() {
    let long = "  v5 = iconst.i64 16\n  v6 = mul v0, v5\n  v7 = sub v6, v1\n  v8 = iconst.i64 496\n  v9 = and v7, v8\n  ret v9";
    let short = |mask: u32, cast: &str| {
        format!("  v5 = iconst.i32 16\n  v6 = trunc.i32 v0\n  v7 = mul v6, v5\n  v8 = trunc.i32 v1\n  v9 = sub v7, v8\n  v10 = iconst.i32 {mask}\n  v11 = and v9, v10\n  v12 = {cast}.i64 v11\n  ret v12")
    };
    holds(long, &short(496, "zext"));
    holds(long, &short(496, "sext"));
    fails(long, &short(497, "zext"));
    fails(long, &short(240, "zext"));
    let sign = "  v5 = iconst.i64 2147483648\n  v6 = and v0, v5\n  ret v6";
    let top = |cast: &str| format!("  v5 = iconst.i32 -2147483648\n  v6 = trunc.i32 v0\n  v7 = and v6, v5\n  v8 = {cast}.i64 v7\n  ret v8");
    holds(sign, &top("zext"));
    fails(sign, &top("sext"));
    let is_even = "  v5 = iconst.i64 6\n  v6 = and v0, v5\n  v7 = iconst.i64 0\n  v8 = cmp.eq v6, v7\n  v9 = zext.i64 v8\n  ret v9";
    let of_a_byte = |mask: u32| format!("  v5 = iconst.i8 {mask}\n  v6 = trunc.i8 v0\n  v7 = and v6, v5\n  v8 = iconst.i8 0\n  v9 = cmp.eq v7, v8\n  v10 = zext.i64 v9\n  ret v10");
    holds(is_even, &of_a_byte(6));
    fails(is_even, &of_a_byte(7));
}

#[test]
fn a_carry_is_a_comparison() {
    let carries = |op: &str, k: &str| format!("  v5 = iconst.i64 {k}\n  v6, v7 = ovf.{op} v0, v5\n  v8 = zext.i64 v7\n  ret v8");
    let compares = |cc: &str, k: &str| format!("  v5 = iconst.i64 {k}\n  v6 = cmp.{cc} v0, v5\n  v7 = zext.i64 v6\n  ret v7");
    holds(&carries("usub", "1"), &compares("eq", "0"));
    fails(&carries("usub", "1"), &compares("eq", "1"));
    holds(&carries("usub", "9"), &compares("ult", "9"));
    fails(&carries("usub", "9"), &compares("ule", "9"));
    fails(&carries("ssub", "9"), &compares("ult", "9"));
    holds(&carries("uadd", "5"), &compares("ugt", "-6"));
    fails(&carries("uadd", "5"), &compares("uge", "-6"));
    fails(&carries("sadd", "5"), &compares("ugt", "-6"));
    let nothing_left = |op: &str| format!("  v5 = {op} v0, v1\n  v6 = iconst.i64 0\n  v7 = cmp.eq v5, v6\n  v8 = zext.i64 v7\n  ret v8");
    let below = |cc: &str| format!("  v5 = cmp.{cc} v0, v1\n  v6 = zext.i64 v5\n  ret v6");
    holds(&nothing_left("usubsat"), &below("ule"));
    fails(&nothing_left("usubsat"), &below("ult"));
    fails(&nothing_left("ssubsat"), &below("ule"));
}

#[test]
fn a_loop_may_carry_a_number_in_two_widths() {
    let before = "func @f(v0: ptr, v1: i64, v2: i64) {
b0:
  v3 = iconst.i64 63
  v4 = iconst.i64 5
  jump b1(v1)
b1(v5: i64):
  v6 = and v5, v3
  v7 = addr v0 + v6 * 8 + 0
  store v5, v7 + 0 align 8
  v8 = add v5, v4
  v9 = cmp.ult v8, v2
  br v9, b1(v8), b2
b2:
  ret
}";
    let after = |first: &str, step: u32, cast: &str| {
        format!(
            "func @f(v0: ptr, v1: i64, v2: i64) {{
b0:
  v3 = iconst.i32 63
  v4 = iconst.i64 5
  v5 = iconst.i32 {step}
  v6 = trunc.i32 {first}
  jump b1(v1, v6)
b1(v7: i64, v8: i32):
  v9 = and v8, v3
  v10 = {cast}.i64 v9
  v11 = addr v0 + v10 * 8 + 0
  store v7, v11 + 0 align 8
  v12 = add v7, v4
  v13 = add v8, v5
  v14 = cmp.ult v12, v2
  br v14, b1(v12, v13), b2
b2:
  ret
}}"
        )
    };
    proven(before, &after("v1", 5, "zext"));
    refuted(before, &after("v2", 5, "zext"));
    refuted(before, &after("v1", 6, "zext"));
    let counted = |widen: &str| {
        format!(
            "func @f(v0: ptr, v1: i32) {{
b0:
  v2 = iconst.i32 1
  v3 = iconst.i32 0
  jump b1(v1)
b1(v4: i32):
  v5 = {widen}.i64 v4
  store v5, v0 + 0 align 8 volatile
  v6 = lshr v4, v2
  v7 = cmp.ne v6, v3
  br v7, b1(v6), b2
b2:
  ret
}}"
        )
    };
    let long = |cast: &str| {
        format!(
            "func @f(v0: ptr, v1: i32) {{
b0:
  v2 = iconst.i32 1
  v3 = iconst.i32 0
  v8 = {cast}.i64 v1
  jump b1(v1, v8)
b1(v4: i32, v5: i64):
  store v5, v0 + 0 align 8 volatile
  v6 = lshr v4, v2
  v9 = {cast}.i64 v6
  v7 = cmp.ne v6, v3
  br v7, b1(v6, v9), b2
b2:
  ret
}}"
        )
    };
    proven(&counted("zext"), &long("zext"));
    refuted(&counted("sext"), &long("zext"));
    refuted(&counted("zext"), &long("sext"));
}

#[test]
fn the_lower_bits_of_what_is_read_are_read_alone() {
    let whole = "  v5 = load.i64 v2 + 0 align 8\n  v6 = iconst.i64 16\n  v7 = mul v5, v6\n  v8 = add v7, v0\n  v9 = iconst.i64 496\n  v10 = and v8, v9\n  v11 = lshr v10, v5\n  ret v11";
    let part = |at: u32, count: &str| {
        format!(
            "  v5 = load.i32 v2 + {at} align 4\n  v6 = iconst.i32 16\n  v7 = mul v5, v6\n  v8 = trunc.i32 v0\n  v9 = add v7, v8\n  v10 = iconst.i32 496\n  v11 = and v9, v10
  v12 = zext.i64 v11\n  v13 = load.{count} v2 + 0 align 1\n  v14 = zext.i64 v13\n  v15 = lshr v12, v14\n  ret v15"
        )
    };
    holds(whole, &part(0, "i32"));
    holds(whole, &part(0, "i8"));
    fails(whole, &part(4, "i32"));
    fails(whole, &part(0, "i32").replace("496", "508"));
    fails(whole, &part(0, "i8").replace("load.i8 v2 + 0", "load.i8 v2 + 1"));
}

#[test]
fn what_a_branch_says_of_a_number_settles_a_smaller_or_larger_one() {
    let way = |cc: &str, k: u32, value: &str| format!("  v5 = iconst.i64 {k}\n  v6 = cmp.{cc} v0, v5\n  v7 = iconst.i64 1\n  br v6, b1, b2\nb1:\n{value}\nb2:\n  ret v1");
    let chosen = |op: &str, k: u32| format!("  v8 = iconst.i64 {k}\n  v9 = {op} v0, v8\n  ret v9");
    let itself = "  ret v0";
    let known = |cc: &str, k: u32, op: &str, by: u32| holds(&way(cc, k, &chosen(op, by)), &way(cc, k, itself));
    let unknown = |cc: &str, k: u32, op: &str, by: u32| fails(&way(cc, k, &chosen(op, by)), &way(cc, k, itself));
    known("ult", 16, "umin", 15);
    unknown("ult", 16, "umin", 14);
    known("uge", 16, "umax", 16);
    unknown("uge", 16, "umax", 17);
    known("ne", 0, "umax", 1);
    unknown("ne", 0, "umax", 2);
    unknown("ne", 1, "umax", 1);
    unknown("slt", 16, "umin", 15);
    let compared = |k: u32| format!("  v8 = iconst.i64 {k}\n  v9 = cmp.ult v0, v8\n  v10 = zext.i64 v9\n  ret v10");
    holds(&way("ult", 16, &compared(16)), &way("ult", 16, "  ret v7"));
    holds(&way("ult", 16, &compared(20)), &way("ult", 16, "  ret v7"));
    fails(&way("ult", 16, &compared(15)), &way("ult", 16, "  ret v7"));
}

#[test]
fn a_part_of_a_turned_number_is_a_part_of_the_number() {
    let turned = |by: u32, mask: u32| format!("  v5 = iconst.i64 {by}\n  v6 = rotl v0, v5\n  v7 = iconst.i64 {mask}\n  v8 = and v6, v7\n  ret v8");
    let moved = |op: &str, by: u32, mask: u32| format!("  v5 = iconst.i64 {by}\n  v6 = {op} v0, v5\n  v7 = iconst.i64 {mask}\n  v8 = and v6, v7\n  ret v8");
    holds(&turned(8, 255), &moved("lshr", 56, 255));
    holds(&turned(72, 255), &moved("lshr", 56, 255));
    fails(&turned(8, 511), &moved("lshr", 56, 511));
    fails(&turned(8, 255), &moved("lshr", 55, 255));
    holds(&turned(8, 65280), &moved("shl", 8, 65280));
    fails(&turned(8, 65408), &moved("shl", 8, 65408));
    fails(&turned(9, 65280), &moved("shl", 8, 65280));
}

#[test]
fn a_place_that_was_read_may_be_read_by_another_name_where_both_are_the_same() {
    let before = "  v5 = addr v2 + v0 * 8 + 0\n  v6 = load.i64 v5 + 0 align 8\n  v7 = iconst.i64 0\n  v8 = cmp.eq v0, v7\n  br v8, b1, b2\nb1:\n  ret v6\nb2:\n  ret v1";
    let after = |k: u32, at: u32| format!("  v5 = addr v2 + v0 * 8 + 0\n  v7 = iconst.i64 {k}\n  v8 = cmp.eq v0, v7\n  br v8, b1, b2\nb1:\n  v6 = load.i64 v2 + {at} align 8\n  ret v6\nb2:\n  ret v1");
    holds(before, &after(0, 0));
    fails(before, &after(0, 8));
    fails(before, &after(1, 0));
}

#[test]
fn a_condition_of_two_parts_says_the_one_when_the_other_is_known() {
    let before = "func @f(v0: ptr, v1: i64) {
b0:
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jump b1(v1)
b1(v4: i64):
  v5 = inttoptr.ptr v4
  v6 = load.i64 v5 + 0 align 1
  v7 = cmp.ugt v6, v3
  v8 = cmp.ne v6, v2
  v9 = and v7, v8
  br v9, b1(v6), b2
b2:
  store v2, v5 + 8 align 1
  ret
}";
    let after = |least: u32, first: &str| {
        format!(
            "func @f(v0: ptr, v1: i64) {{
b0:
  v2 = iconst.i64 0
  v3 = iconst.i64 {least}
  jump b1(v1)
b1(v4: i64):
  v5 = inttoptr.ptr v4
  v6 = load.i64 v5 + 0 align 1
  v8 = cmp.{first} v6, v2
  br v8, b2, b3
b3:
  v7 = cmp.ugt v6, v3
  br v7, b1(v6), b2
b2:
  store v2, v5 + 8 align 1
  ret
}}"
        )
    };
    proven(before, &after(1, "eq"));
    refuted(before, &after(2, "eq"));
    refuted(before, &after(0, "eq"));
    refuted(before, &after(1, "ne"));
}

#[test]
fn bits_are_counted_in_any_width() {
    let small = |op: &str| format!("  v5 = trunc.i8 v0\n  v6 = {op} v5\n  v7 = zext.i64 v6\n  ret v7");
    let large = |op: &str, cast: &str, by: u32| format!("  v5 = trunc.i8 v0\n  v6 = {cast}.i32 v5\n  v7 = {op} v6\n  v8 = iconst.i32 {by}\n  v9 = sub v7, v8\n  v10 = zext.i64 v9\n  ret v10");
    holds(&small("clz"), &large("clz", "zext", 24));
    holds(&small("popcnt"), &large("popcnt", "zext", 0));
    fails(&small("clz"), &large("clz", "zext", 23));
    fails(&small("clz"), &large("clz", "sext", 24));
    fails(&small("popcnt"), &large("popcnt", "sext", 0));
    fails(&small("ctz"), &large("ctz", "zext", 0));
}

#[test]
fn a_part_of_a_word_put_together_is_the_part_that_went_in() {
    let text = |ty: &str, constant: &str| {
        format!(
            "func @f(v0: ptr, v1: ptr) {{
b0:
  v2 = load.i8x16 v1 + 0 align 1
  v3 = add v2, v2
  v4 = bitcast.{ty} v3
  v5 = vconst.{ty} x{constant}
  v6 = or v4, v5
  store v6, v0 + 0 align 1
  ret
}}"
        )
    };
    let digits = "30313233343536373839303132333435";
    let before = text("i64x2", digits);
    proven(&before, &text("i32x4", digits));
    proven(&before, &text("i16x8", digits));
    refuted(&before, &text("i32x4", "30313233343536373839303132333436"));
    refuted(&before, &text("i16x8", "30313233343536373839313032333435"));
}

#[test]
fn a_truth_in_memory_is_a_byte_that_is_not_zero() {
    let text = |read: &str, on: &str, (yes, no): (&str, &str)| {
        format!(
            "func @f(v0: ptr) -> i64 {{
b0:
  v1 = load.{read} v0 + 0 align 1
{on}  br v2, {yes}, {no}
b1:
  v3 = iconst.i64 3
  ret v3
b2:
  v4 = iconst.i64 4
  ret v4
}}"
        )
    };
    let truth = text("b1", "  v2 = select v1, v1, v1\n", ("b1", "b2"));
    let compared = |cc: &str, with: u8| format!("  v5 = iconst.i8 {with}\n  v2 = cmp.{cc} v1, v5\n");
    proven(&truth, &text("i8", &compared("eq", 0), ("b2", "b1")));
    proven(&truth, &text("i8", &compared("eq", 1), ("b1", "b2")));
    refuted(&truth, &text("i8", &compared("eq", 0), ("b1", "b2")));
    refuted(&truth, &text("i8", &compared("eq", 2), ("b1", "b2")));
    refuted(&text("i8", &compared("eq", 0), ("b2", "b1")), &truth);
}

#[test]
fn a_loop_may_carry_a_number_where_it_carried_whether_it_is_zero() {
    let text = |ty: &str, first: &str, step: &str, end: &str| {
        format!(
            "func @f(v0: ptr nonnull deref 800, v1: i64) -> i64 {{
b0:
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.{ty} {first}
  v5 = iconst.i64 100
  jump b1(v2, v4)
b1(v6: i64, v7: {ty}):
  v8 = call @h(v0)
  v9 = add v6, v3
  v10 = cmp.ult v9, v5
{step}  br v10, b1(v9, v11), b2
b2:
{end}  br v12, b3, b4
b3:
  ret v8
b4:
  ret v2
}}"
        )
    };
    let end = "  v12 = select v7, v7, v7\n";
    let before = text("b1", "0", "  v11 = cmp.ne v8, v2\n", end);
    let after = |first: &str, step: &str, cc: &str| text("i64", first, step, &format!("  v12 = cmp.{cc} v7, v2\n"));
    let kept = "  v11 = add v8, v2\n";
    proven(&before, &after("0", kept, "ne"));
    refuted(&before, &after("1", kept, "ne"));
    refuted(&before, &after("0", kept, "eq"));
    refuted(&before, &after("0", "  v11 = add v8, v3\n", "ne"));
}

#[test]
fn what_is_read_is_not_what_was_stored_as_another_class() {
    let text = |names: &str, to: &str, lines: &str| {
        format!(
            "func @f(v0: ptr, v1: i64, v2: i64) -> i64 {{
{names}b0:
  v3 = cmp.eq v1, v2
  br v3, b1, b2
b1:
  v8 = addr v0 + {to} * 8 + 0
  v4 = call @h(v8)
  v5 = inttoptr.ptr v4
{lines}  ret v6
b2:
  ret v2
}}"
        )
    };
    let named = |class: u32, depth: u32| format!("  alias a0 domain 0 class 0 depth {depth}\n  alias a1 domain 0 class {class} depth {depth}\n");
    let written = "  store v2, v5 + 0 align 1 alias a0\n";
    let read = "  v6 = load.i64 v0 + 64 align 1 alias a1\n";
    let before = |class: u32, depth: u32| text(&named(class, depth), "v1", &format!("{written}{read}"));
    let after = text("", "v2", "  store v2, v5 + 0 align 1\n  v6 = load.i64 v0 + 64 align 1\n");
    let early = text("", "v2", "  v6 = load.i64 v0 + 64 align 1\n  store v2, v5 + 0 align 1\n");
    proven(&before(1, 0), &after);
    proven(&before(1, 0), &early);
    refuted(&before(0, 0), &early);
    refuted(&before(1, 1), &early);
    let in_part = |claimed: &str| text(&named(1, 0), "v1", &format!("{written}  v7 = load.{claimed} v0 + 64 align 1 alias a1\n  v6 = load.i64 v0 + 64 align 1\n"));
    proven(&in_part("i64"), &early);
    refuted(&in_part("i32"), &early);
    let only_read = text(&named(1, 0), "v1", &format!("  v7 = load.i64 v5 + 0 align 1 alias a0\n  store v2, v5 + 0 align 1\n{read}"));
    refuted(&only_read, &early);
}

#[test]
fn a_number_read_from_an_equal_memory_is_the_same_number() {
    let text = |stores: [(&str, u32); 2], lines: &str| {
        let [a, b] = stores.map(|(v, at)| format!("  store {v}, v0 + {at} align 1\n"));
        format!(
            "func @f(v0: ptr, v1: ptr, v2: i64, v3: i64) -> i64 {{
b0:
{a}{b}{lines}}}"
        )
    };
    let (there, back) = ([("v2", 0), ("v3", 8)], [("v3", 8), ("v2", 0)]);
    let through = |at: u32| format!("  v4 = load.ptr v1 + {at} align 1\n  v5 = load.i64 v4 + 0 align 8\n  ret v5\n");
    proven(&text(there, &through(0)), &text(back, &through(0)));
    refuted(&text(there, &through(0)), &text(back, &through(8)));
    let other = [("v2", 8), ("v3", 0)];
    refuted(&text(there, &through(0)), &text(other, &through(0)));
    let again = "  store v2, v0 + 0 align 1\n  store v3, v0 + 8 align 1\n";
    let unread = format!("  v4 = load.ptr v1 + 0 align 1\n  v5 = load.i64 v4 + 0 align 8\n{again}  v6 = add v5, v2\n  v7 = sub v6, v5\n  ret v7\n");
    proven(&text(there, &unread), &text(back, &unread));
    refuted(&text(there, &unread), &text(other, &unread));
    let known = |yes: &str, no: &str| format!("  v4 = load.i64 v1 + 0 align 1\n{again}  v5 = iconst.i64 5\n  v6 = cmp.ult v4, v5\n  br v6, {yes}, {no}\nb1:\n  ret v3\nb2:\n  ret v2\n");
    proven(&text(there, &known("b1", "b2")), &text(back, &known("b1", "b2")));
    refuted(&text(there, &known("b1", "b2")), &text(back, &known("b2", "b1")));
    refuted(&text(there, &known("b1", "b2")), &text(other, &known("b1", "b2")));
    let branch = |cc: &str, yes: &str, no: &str| format!("  v4 = load.i64 v1 + 0 align 1\n  v5 = iconst.i64 5\n  v6 = cmp.{cc} v4, v5\n  br v6, {yes}, {no}\nb1:\n  v7 = call @h(v0)\n  ret v7\nb2:\n  ret v2\n");
    let before = text(there, &branch("ult", "b1", "b2"));
    proven(&before, &text(back, &branch("ult", "b1", "b2")));
    proven(&before, &text(back, &branch("uge", "b2", "b1")));
    refuted(&before, &text(back, &branch("ult", "b2", "b1")));
    refuted(&before, &text(back, &branch("ule", "b1", "b2")));
    refuted(&before, &text(other, &branch("ult", "b1", "b2")));
}

#[test]
fn a_read_past_the_end_stays_on_its_way() {
    let text = |ask: &str| {
        format!(
            "func @f(v0: ptr, v1: i64) -> i64 {{
b0:
  v2 = iconst.i64 4095
  v3 = ptrtoint.i64 v0
  v4 = and v3, v2
  v5 = iconst.i64 4064
{ask}b1:
  v7 = load.i8x32 v0 + 0 align 1 ahead plain
  v8 = extract v7, 0
  v9 = zext.i64 v8
  ret v9
b2:
  v10 = load.i8 v0 + 0 align 1
  v11 = zext.i64 v10
  ret v11
}}"
        )
    };
    let before = text("  v6 = cmp.ule v4, v5\n  br v6, b1, b2\n");
    proven(&before, &before.replace("v6 = cmp.ule v4, v5", "v6 = cmp.uge v5, v4"));
    let always = before.replace("  br v6, b1, b2\n", "  jump b1\n").replace("b2:\n  v10 = load.i8 v0 + 0 align 1\n  v11 = zext.i64 v10\n  ret v11\n", "");
    refuted(&before, &always);
}
