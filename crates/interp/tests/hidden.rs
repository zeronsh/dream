use dream_interp::*;
use dream_ir::{parse::parse_module, verify};

const KNOWN: &[(&str, i64)] = &[
    ("v1 = ptrtoint.i64 v0; v2 = global $text+3; v3 = ptrtoint.i64 v2; v4 = sub v3, v1", 3),
    ("v1 = iconst.i64 100; v2 = ptrtoint.i64 v0; v3 = add v2, v1; v4 = sub v3, v2", 100),
    ("v1 = iconst.i64 100; v2 = ptrtoint.i64 v0; v3 = sub v2, v1; v4 = sub v2, v3", 100),
    ("v1 = ptrtoint.i64 v0; v2 = iconst.i64 0; v3 = cmp.eq v1, v2; v4 = zext.i64 v3", 0),
    ("v1 = inttoptr.ptr v9; v2 = cmp.ne v0, v1; v4 = zext.i64 v2", 1),
    ("v1 = global $text+2; v2 = cmp.ult v0, v1; v4 = zext.i64 v2", 1),
    ("v1 = global $text+2; v2 = ptrtoint.i64 v0; v3 = ptrtoint.i64 v1; v5 = cmp.uge v2, v3; v4 = zext.i64 v5", 0),
    ("v1 = ptrtoint.i64 v0; v2 = iconst.i64 1; v3 = add v1, v2; v5 = inttoptr.ptr v3; v6 = load.i8 v5 + 0 align 1; v4 = zext.i64 v6", 98),
    ("store v0, v8 + 0 align 8; v1 = load.i64 v8 + 0 align 8; v2 = ptrtoint.i64 v0; v4 = sub v1, v2", 0),
    ("v1 = ptrtoint.i64 v0; store v1, v8 + 8 align 8; v2 = load.ptr v8 + 8 align 8; v3 = load.i8 v2 + 2 align 1; v4 = zext.i64 v3", 99),
    ("store v0, v8 + 0 align 8; v1 = iconst.i64 8; v2 = addr v8 + v9 * 1 + 8; memcopy v2, v8, v1 align 1; v3 = load.i64 v8 + 8 align 8; v5 = ptrtoint.i64 v0; v4 = sub v3, v5", 0),
    ("v1 = ptrtoint.i64 v0; v2 = cmp.eq v9, v9; v3 = select v2, v1, v9; v4 = sub v3, v1", 0),
    ("v1 = ptrtoint.i64 v0; v2 = call @same(v1); v4 = sub v2, v1", 0),
    ("v1 = iconst.i64 4096; v2 = inttoptr.ptr v1; v3 = ptrtoint.i64 v2; v5 = iconst.i64 12; v4 = lshr v3, v5", 1),
];

const HIDDEN: &[&str] = &[
    "v4 = ptrtoint.i64 v0",
    "v1 = ptrtoint.i64 v0; v2 = iconst.i64 8; v4 = add v1, v2",
    "v1 = ptrtoint.i64 v0; v2 = iconst.i64 1; v4 = and v1, v2",
    "v1 = ptrtoint.i64 v0; v2 = iconst.i64 3; v4 = lshr v1, v2",
    "v1 = ptrtoint.i64 v0; v2 = iconst.i64 3; v4 = mul v1, v2",
    "v1 = ptrtoint.i64 v0; v4 = xor v1, v1",
    "v1 = ptrtoint.i64 v0; v4 = add v1, v1",
    "v1 = ptrtoint.i64 v0; v2 = trunc.i8 v1; v4 = zext.i64 v2",
    "v1 = ptrtoint.i64 v0; v2 = popcnt v1; v4 = add v2, v9",
    "v1 = ptrtoint.i64 v0; v2 = iconst.i64 4096; v3 = cmp.ugt v1, v2; v4 = zext.i64 v3",
    "v1 = ptrtoint.i64 v0; v3 = cmp.slt v1, v9; v4 = zext.i64 v3",
    "v1 = global $other+0; v2 = ptrtoint.i64 v0; v3 = ptrtoint.i64 v1; v4 = sub v2, v3",
    "v1 = global $other+0; v2 = cmp.eq v0, v1; v4 = zext.i64 v2",
    "v1 = global $other+0; v2 = cmp.ult v0, v1; v4 = zext.i64 v2",
    "v1 = ptrtoint.i64 v0; v2 = iconst.i64 100; v3 = sub v1, v2; v5 = cmp.eq v3, v9; v4 = zext.i64 v5",
    "store v0, v8 + 0 align 8; v4 = load.i64 v8 + 0 align 8",
    "store v0, v8 + 0 align 8; v1 = load.i8 v8 + 1 align 1; v4 = zext.i64 v1",
    "store v0, v8 + 0 align 8; v1 = load.i32 v8 + 4 align 4; v4 = zext.i64 v1",
    "store v0, v8 + 0 align 8; v1 = iconst.i8 7; store v1, v8 + 0 align 1; v4 = load.i64 v8 + 0 align 8",
    "store v0, v8 + 0 align 8; v1 = iconst.i64 4; v2 = addr v8 + v9 * 1 + 8; memcopy v2, v8, v1 align 1; v3 = load.i32 v8 + 8 align 4; v4 = zext.i64 v3",
    "store v0, v8 + 0 align 8; v1 = load.i64x2 v8 + 0 align 8; v4 = extract v1, 0",
    "v1 = ptrtoint.i64 v0; v4 = call @halved(v1)",
    "v1 = ptrtoint.i64 v0; v4 = call @chosen(v1)",
    "v1 = ptrtoint.i64 v8; v2 = iconst.i64 15; v4 = and v1, v2",
];

fn came_out(body: &str, hides: bool) -> Outcome {
    let body = body.replace("; ", "\n  ");
    let text = format!(
        "global $text align 1 x61626364\nglobal $other align 1 x61626364\n\nfunc @same(v0: i64) -> i64 {{\nb0:\n  ret v0\n}}\n\nfunc @halved(v0: i64) -> i64 {{\nb0:\n  v1 = iconst.i64 1\n  v2 = lshr v0, v1\n  ret v2\n}}\n\nfunc @chosen(v0: i64) -> i64 {{\nb0:\n  switch v0 [1: b1, else b2]\nb1:\n  ret v0\nb2:\n  v1 = iconst.i64 4\n  ret v1\n}}\n\nfunc @f() -> i64 {{\n  slot s0 16 align 16\nb0:\n  v9 = iconst.i64 0\n  v8 = slotaddr s0+0\n  v0 = global $text+0\n  {body}\n  ret v4\n}}\n"
    );
    let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    verify::module(&m).unwrap_or_else(|e| panic!("{e:?}\n{text}"));
    let mut machine = Machine::new(&m);
    if hides {
        machine.hide_addresses();
    }
    machine.call(m.find("f").unwrap(), &[])
}

#[test]
fn what_does_not_depend_on_where_something_lies_is_worked_out() {
    for (body, wanted) in KNOWN {
        for hides in [false, true] {
            let Outcome::Returned(all) = came_out(body, hides) else { panic!("{body} {hides}: {:?}", came_out(body, hides)) };
            assert_eq!((all[0].w[0] as i64, all[0].prov), (*wanted, 0), "{body} {hides}");
        }
    }
}

#[test]
fn what_depends_on_where_something_lies_never_comes_out_as_a_number() {
    for body in HIDDEN {
        assert!(matches!(came_out(body, false), Outcome::Returned(_)), "{body}: {:?}", came_out(body, false));
        match came_out(body, true) {
            Outcome::Returned(all) => assert!(all[0].prov != 0, "{body} came out as {:#x}", all[0].w[0]),
            other => assert!(format!("{other:?}").contains("where something lies"), "{body}: {other:?}"),
        }
    }
}
