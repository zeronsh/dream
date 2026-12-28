use dream_gpu::{Ready, TROUBLE, Within};
use dream_ir::{FuncId, Inst, parse};

const ROOM: usize = 16;

fn kernel(body: &str) -> Ready {
    let text = format!(
        "narrow

declare @gpu.trouble(i32)

func @shader(v0: i32, v1: ptr32 noalias nonnull align 4, v2: ptr32 noalias nonnull align 4) {{
b0:
  v10 = addr v1 + 0
  v11 = addr v1 + 4
  v12 = load.i32 v10 + 0 align 4
  v13 = load.i32 v11 + 0 align 4
  v14 = iconst.i32 1
  v15 = iconst.i32 2
  v16 = add v12, v13
  v17 = xor v16, v14
  v18 = cmp.ult v17, v13
  v19 = xor v13, v15
  v20 = add v19, v14
  v21 = cmp.ult v12, v20
  v22 = cmp.ult v0, v12
  v24 = zext.i64 v0
  v23 = addr v2 + v24 * 4 + 0
{body}b80:
  call @gpu.trouble(v14)
  ret
b81:
  call @gpu.trouble(v15)
  ret
}}
"
    );
    let parsed = parse::parse_module(&text).unwrap_or_else(|e| panic!("{e:?}\n{text}"));
    let mut module = dream_ir::Module { narrow: true, ..Default::default() };
    let mut f = parsed.bodies[parsed.find("shader").unwrap()].clone().unwrap();
    let id = module.declare("shader", f.sig.clone(), Default::default());
    let tell = module.declare(TROUBLE, parsed.decls[parsed.find(TROUBLE).unwrap()].sig.clone(), dream_ir::FuncAttrs { cold: true, ..Default::default() });
    for i in f.insts.ids().collect::<Vec<_>>() {
        if let Inst::Call(_, args) = f.insts[i].op {
            f.insts[i].op = Inst::Call(dream_ir::Callee::Func(tell), args);
        }
    }
    module.define(id, f);
    Ready { module, troubles: vec![], own: Default::default(), counts: vec![], within: vec![], is_exact: false }
}

fn stores(r: &Ready) -> usize {
    let f = r.module.bodies[FuncId(0)].as_ref().unwrap();
    f.blocks.iter().flat_map(|b| &b.insts).filter(|i| matches!(f.insts[**i].op, Inst::Store(..))).count()
}

fn halves(body: &str) -> (Ready, Option<(u32, Ready)>) {
    let mut r = kernel(body);
    let early = r.done_early(1, 8, ROOM, true, true).unwrap();
    (r, early.otherwise)
}

const WORK: &str = "  br v21, b2, b3
b2:
  store v0, v23 + 0 align 4
  ret
b3:
  br v22, b4, b81
b4:
  store v12, v23 + 0 align 4
  ret
";

#[test]
fn a_question_with_one_answer_that_only_fails_makes_no_second_shader() {
    let (one, other) = halves("  br v18, b2, b80\nb2:\n  store v0, v23 + 0 align 4\n  ret\n");
    assert!(other.is_none());
    assert_eq!((stores(&one), one.stops()), (1, 1));
}

#[test]
fn a_question_that_only_fails_leaves_the_split_to_the_next() {
    let (alone, other) = halves(WORK);
    let (_, other) = other.unwrap();
    assert_eq!((stores(&alone), alone.stops(), stores(&other), other.stops()), (1, 0, 1, 1));
    for ask in ["br v18, b1, b80", "br v18, b80, b1"] {
        let (few, other) = halves(&format!("  {ask}\nb1:\n{WORK}"));
        let (_, other) = other.unwrap();
        assert_eq!((stores(&few), few.stops(), stores(&other), other.stops()), (1, 1, 1, 2), "{ask}");
    }
}

fn chooses(r: &Ready) -> usize {
    let f = r.module.bodies[FuncId(0)].as_ref().unwrap();
    f.blocks.iter().flat_map(|b| &b.insts).filter(|i| matches!(f.insts[**i].op, Inst::Select(..))).count()
}

#[test]
fn whether_a_place_lies_in_a_picture_is_asked_once_for_all() {
    let body = "  br v22, b2, b3
b2:
  v30 = cmp.ult v0, v13
  v31 = select v30, v12, v14
  store v31, v23 + 0 align 4
  ret
b3:
  ret
";
    let asks = |within: Vec<Within>| {
        let mut r = kernel(body);
        r.within = within;
        let early = r.done_early(1, 8, ROOM, true, true);
        (r, early.and_then(|e| e.otherwise))
    };
    let (one, other) = asks(vec![Within { input: 0, at: 0 }]);
    let (at, other) = other.unwrap();
    assert_eq!((chooses(&one), stores(&one), at, chooses(&other), stores(&other)), (0, 1, 8, 1, 1));
    for within in [vec![], vec![Within { input: 0, at: 4 }]] {
        let (one, other) = asks(within);
        assert_eq!((chooses(&one), other.is_none()), (1, true));
    }
}

#[test]
fn what_lies_beyond_the_limit_is_brought_below_it() {
    let body = "  v40 = addr v1 + 40
  v41 = load.i32 v40 + 0 align 4
  v42 = load.i32 v40 + 4 align 4
  v43 = add v41, v42
  v44 = add v43, v17
  store v44, v23 + 0 align 4
  ret
";
    let reads = |limit: u32| {
        let mut r = kernel(body);
        let early = r.done_early_below(limit, 1, 8, 8, true, true).unwrap();
        (r.reads_of(1, 48), dream_ir::print::function(Some(&r.module), "early", &early.f))
    };
    for limit in [48, 24, 16, 12, 8] {
        let (read, early) = reads(limit);
        assert_eq!(read <= limit, limit >= 12, "{limit}: {read}\n{early}");
    }
}
