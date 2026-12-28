use dream_gpu::{Access, Code, Count, Input, Interface, Ready, Stage, Target, Tongue};
use dream_ir::parse;

const FACE: [Input; 7] = [
    Input::Lane,
    Input::Group,
    Input::Given,
    Input::Shared { place: 0, access: Access::Writes, size: 1024 },
    Input::Buffer { place: 0, access: Access::Reads, size: 4 },
    Input::Buffer { place: 1, access: Access::Reads, size: 4 },
    Input::Buffer { place: 2, access: Access::Writes, size: 4 },
];
const MEET: &str = "  call @gpu.meet(v3)\n";
const FIRST: &str = "b0:
  v10 = addr v3 + v0 * 4 + 0
  v11 = iconst.i32 16
  v12 = iconst.i32 1
  v13 = iconst.i32 0
  v33 = addr v2 + 0
  v34 = addr v2 + 4
  v14 = load.i32 v33 + 0 align 4
  v15 = load.i32 v34 + 0 align 4
  v16 = add v0, v1
  v17 = add v16, v12
  v18 = addr v5 + v16 * 4 + 0
  v28 = addr v5 + v16 * 4 + 4
  v29 = addr v5 + v17 * 4 + 0
  store v13, v10 + 0 align 4
  call @gpu.meet(v3)
  v19 = addr v4 + v0 * 4 + 0
  v20 = load.i32 v19 + 0 align 4
  store v20, v10 + 0 align 4
  call @gpu.meet(v3)
  v21 = xor v0, v12
  v22 = addr v3 + v21 * 4 + 0
  v23 = load.i32 v22 + 0 align 4
  v24 = cmp.ult v16, v14
  v25 = cmp.ult v17, v14
  v26 = cmp.ult v23, v15
  v27 = addr v6 + v0 * 4 + 0
";

fn written(body: &str) -> String {
    let text = format!(
        "narrow

declare @gpu.meet(ptr32)

func @shader(v0: i32, v1: i32, v2: ptr32 noalias nonnull, v3: ptr32 noalias nonnull align 4, v4: ptr32 noalias nonnull align 4, v5: ptr32 noalias nonnull align 4, v6: ptr32 noalias nonnull align 4) {{
{FIRST}{body}}}
"
    );
    let parsed = parse::parse_module(&text).unwrap_or_else(|e| panic!("{e:?}\n{text}"));
    let mut module = dream_ir::Module { narrow: true, ..Default::default() };
    let mut f = parsed.bodies[parsed.find("shader").unwrap()].clone().unwrap();
    let id = module.declare("shader", f.sig.clone(), Default::default());
    let meet = module.declare("gpu.meet", parsed.decls[parsed.find("gpu.meet").unwrap()].sig.clone(), Default::default());
    for i in f.insts.ids().collect::<Vec<_>>() {
        if let dream_ir::Inst::Call(_, args) = f.insts[i].op {
            f.insts[i].op = dream_ir::Inst::Call(dream_ir::Callee::Func(meet), args);
        }
    }
    module.define(id, f);
    let ready = Ready { module, troubles: vec![], own: Default::default(), counts: vec![Count { buffer: 5, given: 2, at: 0, size: 4 }], within: vec![], is_exact: false };
    let face = Interface { stage: Stage::Kernel(256), down: 1, group: 0, inputs: FACE.to_vec(), outputs: vec![], given: 16, given_at: 7, count_at: None, trouble: None };
    let code = ready.write(&face, "main", &Target::Text(Tongue::Wgsl)).unwrap_or_else(|e| panic!("{}\n{text}", e.message));
    let Code::Text(text) = code else { unreachable!() };
    let top = text.split("workgroupBarrier();").next().unwrap();
    top[top.find("fn main").unwrap()..].into()
}

fn before_the_first_meeting(body: &str) -> usize {
    let top = written(body);
    ["b1[", "b2["].iter().map(|b| top.matches(b).count()).sum()
}

fn guarded(tests: &[&str], load: &str) -> usize {
    let mut body = String::new();
    for (k, test) in tests.iter().enumerate() {
        body += &format!("  br {test}, b{}, b90\nb{}:\n", k + 1, k + 1);
    }
    before_the_first_meeting(&format!("{body}{load}  jump b90\nb90:\n  ret\n"))
}

const OWN: &str = "  v50 = load.i32 v18 + 0 align 4\n  store v50, v27 + 0 align 4\n";
const NEXT: &str = "  v51 = load.i32 v28 + 0 align 4\n  store v51, v27 + 0 align 4\n";

#[test]
fn what_no_wait_can_change_is_loaded_before_the_first() {
    assert_eq!(before_the_first_meeting(&format!("{OWN}  ret\n")), 1);
    assert_eq!(before_the_first_meeting(&format!("{OWN}  v52 = load.i32 v28 + 0 align 4\n  store v52, v27 + 0 align 4\n  ret\n")), 2);
    assert_eq!(guarded(&["v24"], OWN), 1);
    assert_eq!(guarded(&["v24", "v25"], NEXT), 1);
}

fn chained(second: &str, next: &str) -> String {
    format!(
        "  v31 = addr v5 + v17 * 4 + 4
  v53 = add v17, v12
  v54 = cmp.ult v17, v15
  v55 = cmp.ult v53, v14
  v56 = cmp.uge v17, v14
  br v24, b1, b90
b1:
{OWN}  v60 = cmp.ult v23, v50
  br v60, b2, b90
b2:
  br {second}
b3:
{next}  jump b90
b90:
  ret
"
    )
}

fn both(second: &str, next: &str) -> usize {
    before_the_first_meeting(&chained(second, next))
}

#[test]
fn a_check_of_what_is_loaded_first_is_passed_only_by_what_lies_inside() {
    assert_eq!(both("v25, b3, b90", NEXT), 2);
    assert_eq!(both("v56, b90, b3", NEXT), 2);
    assert_eq!(written(&chained("v56, b90, b3", NEXT)), written(&chained("v25, b3, b90", NEXT)));
    assert_eq!(both("v25, b3, b90", &NEXT.replace("v28", "v29")), 2);
    assert_eq!(both("v26, b3, b90", &NEXT.replace("v28", "v29")), 1);
    assert_eq!(both("v26, b3, b90", NEXT), 1);
    assert_eq!(both("v54, b3, b90", NEXT), 1);
    assert_eq!(both("v55, b3, b90", NEXT), 1);
    assert_eq!(both("v56, b3, b90", NEXT), 1);
    assert_eq!(both("v25, b3, b90", &NEXT.replace("v28", "v31")), 1);
}

#[test]
fn a_load_that_is_not_sure_to_be_reached_stays() {
    assert_eq!(guarded(&["v26"], OWN), 0);
    assert_eq!(guarded(&["v24", "v26"], OWN), 0);
    assert_eq!(guarded(&["v26", "v24"], OWN), 0);
    let met = |one: &str| before_the_first_meeting(&format!("  br v26, b1, b2\nb1:\n  {one}\nb2:\n  jump b3\nb3:\n{OWN}  jump b90\nb90:\n  ret\n"));
    assert_eq!(met("jump b3"), 1);
    assert_eq!(met("br v24, b3, b90"), 0);
    let chosen = |last: &str| before_the_first_meeting(&format!("  switch v23 [0: b3, 1: b3, 2: b2, else {last}]\nb2:\n  jump b3\nb3:\n{OWN}  jump b90\nb90:\n  ret\n"));
    assert_eq!(chosen("b3"), 1);
    assert_eq!(chosen("b90"), 0);
}

#[test]
fn what_others_write_or_a_round_chooses_stays() {
    let of = |p: &str| before_the_first_meeting(&format!("  v50 = load.i32 {p} + 0 align 4\n  store v50, v22 + 0 align 4\n  ret\n"));
    assert_eq!(of("v18"), 1);
    assert_eq!(of("v27"), 0);
    assert_eq!(before_the_first_meeting(&format!("  v32 = addr v5 + v23 * 4 + 0\n{}  ret\n", OWN.replace("v18", "v32"))), 0);
    assert_eq!(before_the_first_meeting(&format!("  jump b1(v13)\nb1(v40: i32):\n{OWN}  v41 = add v40, v12\n  v42 = cmp.ult v41, v23\n  br v42, b1(v41), b2\nb2:\n  ret\n")), 0);
}
