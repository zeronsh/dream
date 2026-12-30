use dream_gpu::{Access, Input, Ready};
use dream_ir::parse;

const FACE: [Input; 7] = [
    Input::Lane,
    Input::Group,
    Input::Given,
    Input::Shared { place: 0, access: Access::Writes, size: 256 },
    Input::Buffer { place: 0, access: Access::Writes, size: 4 },
    Input::Buffer { place: 1, access: Access::Reads, size: 4 },
    Input::Buffer { place: 2, access: Access::Shares, size: 4 },
];
const MEET: &str = "  call @gpu.meet(v3)\n";

fn settled(body: &str) -> Result<usize, String> {
    let text = format!(
        "narrow

declare @gpu.meet(ptr32)

func @shader(v0: i32, v1: i32, v2: ptr32 noalias nonnull, v3: ptr32 noalias nonnull align 4, v4: ptr32 noalias nonnull align 4, v5: ptr32 noalias nonnull align 4, v6: ptr32 noalias nonnull align 4) {{
  slot s0 16 align 4
{body}}}
"
    );
    let parsed = parse::parse_module(&text).unwrap_or_else(|e| panic!("{e:?}\\n{text}"));
    let mut module = dream_ir::Module { narrow: true, ..Default::default() };
    let old = parsed.find("shader").unwrap();
    let meet = parsed.decls[parsed.find("gpu.meet").unwrap()].clone();
    let mut f = parsed.bodies[old].clone().unwrap();
    let id = module.declare("shader", f.sig.clone(), Default::default());
    let meet = module.declare("gpu.meet", meet.sig, Default::default());
    for i in f.insts.ids().collect::<Vec<_>>() {
        if let dream_ir::Inst::Call(_, args) = f.insts[i].op {
            f.insts[i].op = dream_ir::Inst::Call(dream_ir::Callee::Func(meet), args);
        }
    }
    module.define(id, f);
    let ready = Ready { module, troubles: vec![], own: Default::default(), counts: vec![], within: vec![], is_exact: false };
    let done = ready.settled(&mut FACE.clone()).map_err(|e| e.message)?.expect("a kernel that meets");
    Ok(done.module.to_string().matches("call @gpu.meet").count())
}

fn goes_on_if(told: &str) -> Result<usize, String> {
    settled(&format!("b0:\n{told}  br v20, b8, b9\nb8:\n{MEET}  jump b9\nb9:\n  ret\n"))
}

#[test]
fn what_tells_whether_a_group_goes_on_is_the_same_for_all_of_its_runs() {
    let is_zero = "  v18 = iconst.i32 0\n  v20 = cmp.eq v19, v18\n";
    let same = [
        "  v19 = add v1, v1\n",
        "  v19 = load.i32 v2 + 4 align 4\n",
        "  v10 = addr v2 + v1 * 4 + 0\n  v19 = load.i32 v10 + 0 align 4\n",
        "  v19 = load.i32 v3 + 12 align 4\n",
        "  v10 = addr v3 + v0 * 4 + 0\n  store v0, v10 + 0 align 4\n  call @gpu.meet(v3)\n  v19 = load.i32 v3 + 12 align 4\n",
        "  v19 = load.i32 v5 + 0 align 4\n",
        "  v10 = slotaddr s0+0\n  store v1, v10 + 0 align 4\n  v19 = load.i32 v10 + 0 align 4\n",
        "  v10 = iconst.i32 3\n  v11 = cmp.eq v1, v10\n  br v11, b1, b2(v1)\nb1:\n  jump b2(v10)\nb2(v19: i32):\n",
    ];
    let apart = [
        "  v19 = add v0, v1\n",
        "  v10 = addr v2 + v0 * 4 + 0\n  v19 = load.i32 v10 + 0 align 4\n",
        "  v10 = addr v3 + v0 * 4 + 0\n  v19 = load.i32 v10 + 0 align 4\n",
        "  v10 = addr v3 + v0 * 4 + 0\n  v11 = addr v10 + 4\n  v19 = load.i32 v11 + 0 align 4\n",
        "  v10 = addr v3 + v0 * 4 + 0\n  store v0, v10 + 0 align 4\n  v19 = load.i32 v3 + 12 align 4\n",
        "  v10 = addr v3 + v0 * 4 + 0\n  call @gpu.meet(v3)\n  store v0, v10 + 0 align 4\n  v19 = load.i32 v3 + 12 align 4\n",
        "  v10 = addr v5 + v0 * 4 + 0\n  v19 = load.i32 v10 + 0 align 4\n",
        "  v19 = load.i32 v4 + 0 align 4\n",
        "  v19 = armw.add v6, v1 relaxed\n",
        "  v10 = slotaddr s0+0\n  store v0, v10 + 0 align 4\n  v19 = load.i32 v10 + 0 align 4\n",
        "  v10 = slotaddr s0+0\n  v11 = addr v10 + v0 * 4 + 0\n  store v1, v11 + 0 align 4\n  v19 = load.i32 v10 + 0 align 4\n",
        "  v10 = slotaddr s0+0\n  v11 = addr v10 + v0 * 4 + 0\n  v19 = load.i32 v11 + 0 align 4\n",
        "  v10 = iconst.i32 3\n  v11 = cmp.eq v0, v10\n  br v11, b1, b2(v1)\nb1:\n  jump b2(v10)\nb2(v19: i32):\n",
        "  v10 = iconst.i32 3\n  v11 = cmp.eq v0, v10\n  v12 = slotaddr s0+0\n  store v1, v12 + 0 align 4\n  br v11, b1, b2\nb1:\n  store v10, v12 + 0 align 4\n  jump b2\nb2:\n  v19 = load.i32 v12 + 0 align 4\n",
        "  v10 = iconst.i32 1\n  jump b1(v10)\nb1(v19: i32):\n  v11 = add v19, v10\n  v12 = cmp.ult v11, v0\n  br v12, b1(v11), b2\nb2:\n",
    ];
    for told in same {
        assert!(goes_on_if(&format!("{told}{is_zero}")).is_ok(), "refused:\n{told}");
    }
    for told in apart {
        assert!(goes_on_if(&format!("{told}{is_zero}")).is_err(), "taken:\n{told}");
    }
}

#[test]
fn what_a_loop_hands_on_is_the_same_only_if_no_turn_makes_it_anew() {
    let is_zero = "  v18 = iconst.i32 0\n  v20 = cmp.eq v19, v18\n";
    let leaves = |made: &str, first: &str, ways: &str, last: &str, by: &str| {
        let told = format!(
            "  v10 = iconst.i32 1
  v9 = load.i32 v5 + 0 align 4
  jump b1(v10, v9, {first})
b1(v11: i32, v12: i32, v21: i32):
  v13 = add v11, v10
{made}{by}  v14 = cmp.ult v13, v22
  br v14, b3, b2({last})
b3:
{ways}
b2(v19: i32):
"
        );
        goes_on_if(&format!("{told}{is_zero}"))
    };
    let on = "  jump b1(v13, v12, v21)";
    let own = "  v22 = add v0, v10\n";
    let read = "  v30 = addr v5 + v0 * 4 + 0\n  v22 = load.i32 v30 + 0 align 4\n";
    let two = |last: &str| format!("  v31 = cmp.eq v13, v0\n  br v31, b2({last}), b4\nb4:\n{on}");
    let made = [
        ("", "v13"),
        ("", "v11"),
        ("  v15 = mul v11, v1\n", "v15"),
        ("  v15 = addr v5 + v11 * 4 + 0\n  v16 = load.i32 v15 + 0 align 4\n", "v16"),
        ("  v15 = addr v2 + v13 * 4 + 0\n  v16 = load.i32 v15 + 0 align 4\n", "v16"),
        ("  v15 = addr v3 + v13 * 4 + 0\n  v16 = load.i32 v15 + 0 align 4\n", "v16"),
        ("  v16 = aload.i32 v6 relaxed\n", "v16"),
        ("  store v13, v3 + 0 align 4\n  v16 = load.i32 v3 + 0 align 4\n", "v16"),
        ("  v16 = load.i32 v4 + 0 align 4\n", "v16"),
        ("  v15 = slotaddr s0+0\n  store v11, v15 + 0 align 4\n  v16 = load.i32 v15 + 0 align 4\n", "v16"),
    ];
    for by in [own, read] {
        for last in ["v12", "v9", "v1"] {
            assert!(leaves("", "v9", on, last, by).is_ok(), "refused: {last}");
            assert!(leaves("", "v9", &two(last), last, by).is_ok(), "refused: {last}");
        }
        for (made, last) in made {
            assert!(leaves(made, "v9", on, last, by).is_err(), "taken:\n{made}{last}");
            assert!(leaves(made, "v9", &two(last), last, by).is_err(), "taken:\n{made}{last}");
        }
        assert!(leaves("", "v9", "  jump b1(v13, v12, v13)", "v21", by).is_err());
        assert!(leaves("", "v1", "  jump b1(v13, v21, v12)", "v21", by).is_err());
        assert!(leaves("", "v0", on, "v21", by).is_err());
        assert!(leaves("", "v9", &two("v1"), "v12", by).is_err());
        assert!(leaves("", "v9", &two("v13"), "v12", by).is_err());
    }
}

#[test]
fn what_is_known_late_of_a_loop_counts_from_its_first_round_on() {
    let turns = |from: &str| {
        settled(&format!(
            "b0:
  v10 = iconst.i32 4
  jump b1(v1, v1, v1)
b1(v11: i32, v12: i32, v13: i32):
  v14 = cmp.ult v11, v10
  br v14, b2, b3
b2:
{MEET}  v15 = add v11, v10
  jump b1(v12, v13, {from})
b3:
  ret
"
        ))
    };
    assert!(turns("v15").is_ok());
    assert!(turns("v0").is_err());
}

#[test]
fn a_loop_that_some_runs_leave_does_nothing_together() {
    let turns = |leaves: &str| {
        settled(&format!(
            "b0:
  v10 = iconst.i32 0
  v11 = iconst.i32 1
  jump b1(v10)
b1(v12: i32):
  v13 = cmp.eq v12, {leaves}
  br v13, b3, b2
b2:
{MEET}  v14 = add v12, v11
  jump b1(v14)
b3:
  ret
"
        ))
    };
    assert!(turns("v1").is_ok());
    assert!(turns("v0").is_err());
}

#[test]
fn runs_wait_for_each_other_where_one_reads_what_another_wrote() {
    let between = |to: &str, from: &str| settled(&format!("b0:\n  v10 = iconst.i32 1\n  v11 = zext.i64 v0\n{to}{MEET}{from}  store v21, v4 + 0 align 4\n  ret\n")).unwrap();
    let own = "  v12 = addr v3 + v0 * 4 + 0\n  store v1, v12 + 0 align 4\n";
    let own_read = "  v20 = addr v3 + v0 * 4 + 0\n  v21 = load.i32 v20 + 0 align 4\n";
    assert_eq!(between(own, own_read), 0);
    assert_eq!(between(own, "  v21 = load.i32 v3 + 0 align 4\n"), 1);
    assert_eq!(between(own, "  v19 = xor v0, v10\n  v20 = addr v3 + v19 * 4 + 0\n  v21 = load.i32 v20 + 0 align 4\n"), 1);
    assert_eq!(between(own, "  v20 = addr v3 + v0 * 4 + 4\n  v21 = load.i32 v20 + 0 align 4\n"), 1);
    assert_eq!(between("  v12 = addr v3 + v0 * 8 + 0\n  store v1, v12 + 0 align 4\n", own_read), 1);
    assert_eq!(between(own, "  v20 = addr v3 + v0 * 4 + 0\n  v21 = load.i32 v20 + 4 align 4\n"), 1);
    assert_eq!(between(own, "  v20 = addr v3 + v0 * 4 + 0\n  v22 = load.i64 v20 + 0 align 4\n  v21 = trunc.i32 v22\n"), 1);
    assert_eq!(between("  v12 = load.i32 v3 + 0 align 4\n", "  v21 = load.i32 v3 + 0 align 4\n"), 0);
    assert_eq!(between("  v12 = load.i32 v3 + 0 align 4\n", "  v20 = addr v3 + v0 * 4 + 0\n  store v1, v20 + 0 align 4\n  v21 = add v0, v0\n"), 1);
}
