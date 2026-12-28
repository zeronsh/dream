use crate::Ready;
use crate::beside::tells;
use crate::checks::Apart;
use crate::doubts::is_quiet;
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{Block, Function, Inst, Mem, Target, Term};

const MOST: usize = 48;

struct Plan {
    at: Block,
    next: Block,
    ends: Vec<Block>,
}

fn asked_again(f: &Function, cfg: &Cfg, b: Block, out: Target, next: Target) -> bool {
    let d = &f.blocks[out.block];
    let Term::Br { then, els, .. } = d.term else { return false };
    let leads = |t: Target| t.block == next.block && t.args.is_empty();
    out.args.is_empty() && d.params.is_empty() && cfg.preds[out.block][..] == [b] && d.insts.iter().all(|i| f.insts[*i].op.is_pure() && !f.insts[*i].op.may_ub()) && (tells(f, then) && leads(els) || tells(f, els) && leads(then))
}

fn plan(names: &[String], own: &[(u32, Ready)], f: &Function, cfg: &Cfg, loops: &Loops, at: Block) -> Option<Plan> {
    let Term::Br { cond, then, els, .. } = f.blocks[at].term else { return None };
    if loops.of[at].is_some() {
        return None;
    }
    let (out, next) = [(then, els), (els, then)].into_iter().find(|(out, next)| f.blocks[out.block].cold && next.args.is_empty() && (tells(f, *out) && cfg.preds[out.block].len() == 1 || asked_again(f, cfg, at, *out, *next)))?;
    let next = next.block;
    if cfg.preds[next].iter().any(|p| *p != at && *p != out.block) {
        return None;
    }
    let ends_empty = |b: Block| matches!(f.blocks[b].term, Term::Ret(_)) && f.blocks[b].insts.is_empty() && f.blocks[b].params.is_empty();
    let rest: Vec<Block> = cfg.rpo.iter().copied().filter(|b| cfg.dominates(next, *b)).collect();
    let mut apart = Apart::of(f, cond);
    let (mut all, mut ends) = (0, vec![]);
    for &b in &rest {
        if loops.of[b].is_some() {
            return None;
        }
        for i in &f.blocks[b].insts {
            let op = &f.insts[*i].op;
            let is_free = match *op {
                Inst::Load(ty, p, off, m) => !m.has(Mem::VOLATILE) && apart.is_place_apart(f, p, off, ty.bytes()),
                Inst::Store(v, p, off, m) => !m.has(Mem::VOLATILE) && apart.is_place_apart(f, p, off, f.ty(v).bytes()),
                _ => is_quiet(names, own, op),
            };
            if !is_free {
                return None;
            }
            all += !op.is_const() as usize;
        }
        let mut leaves = matches!(f.blocks[b].term, Term::Ret(_));
        let mut is_whole = true;
        f.successors(b, |t| {
            if !rest.contains(&t.block) {
                leaves = true;
                is_whole &= ends_empty(t.block);
            }
        });
        if !is_whole {
            return None;
        }
        if leaves {
            ends.push(b);
        }
    }
    (all <= MOST && !ends.is_empty()).then_some(Plan { at, next, ends })
}

fn carry(f: &mut Function, p: Plan) {
    let to = |block| Target { block, args: Default::default() };
    let (end, done) = (f.add_block(), f.add_block());
    let span = f.blocks[p.at].term_span;
    let mut asked = std::mem::replace(&mut f.blocks[p.at].term, Term::Jump(to(p.next)));
    let turned = |f: &Function, t: &mut Target, on: Block| {
        if t.block == p.next || matches!(f.blocks[t.block].term, Term::Ret(_)) && f.blocks[t.block].insts.is_empty() {
            *t = to(on);
        }
    };
    let Term::Br { then, els, .. } = &mut asked else { unreachable!() };
    let out = if then.block == p.next { els.block } else { then.block };
    turned(f, then, done);
    turned(f, els, done);
    let mut again = std::mem::replace(&mut f.blocks[out].term, Term::None);
    if let Term::Br { then, els, .. } = &mut again {
        turned(f, then, done);
        turned(f, els, done);
    }
    f.blocks[out].term = again;
    for b in p.ends {
        let mut term = std::mem::replace(&mut f.blocks[b].term, Term::None);
        match &mut term {
            Term::Ret(_) => term = Term::Jump(to(end)),
            Term::Jump(t) => turned(f, t, end),
            Term::Br { then, els, .. } => {
                turned(f, then, end);
                turned(f, els, end);
            }
            _ => {}
        }
        f.blocks[b].term = term;
    }
    f.blocks[end].term = asked;
    f.blocks[end].term_span = span;
    f.blocks[done].term = Term::Ret(Default::default());
}

pub fn ask_at_the_very_end(names: &[String], own: &[(u32, Ready)], f: &mut Function) {
    if !f.sig.rets.is_empty() {
        return;
    }
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    let found = cfg.rpo.iter().rev().find_map(|b| plan(names, own, f, &cfg, &loops, *b));
    if let Some(p) = found {
        carry(f, p);
    }
}

#[cfg(test)]
mod tests {
    use dream_ir::{Block, Cc, FuncId, Inst, Term, Value, parse::parse_module, verify};

    const OWN: &str = "  v30 = zext.i64 v0\n  v31 = addr v12 + v30 * 4 + 0\n";
    const PUT: &str = "  store v20, v31 + 0 align 4\n";
    const LEAVES: &str = "  ret\n";

    fn is_asked_at_the_end(before: &str, rest: &str, cold: &str) -> bool {
        let m = parse_module(&format!(
            "declare @gpu.trouble(i32)
declare @gpu.meet(ptr)
func @main(v0: i32, v1: ptr, v11: ptr, v12: ptr) {{
b0:
  v2 = load.i32 v1 + 0 align 4
  v3 = load.i32 v1 + 4 align 4
  v4 = load.i32 v1 + 8 align 4
  v5 = iconst.i32 1
  v6 = iconst.i32 0
  v7 = cmp.ult v0, v2
  br v7, b1, b9
b1:
  v8 = zext.i64 v0
  v9 = addr v11 + v8 * 8 + 0
  v13 = load.i32 v9 + 0 align 4
  v14 = load.i32 v9 + 4 align 4
  v20 = add v13, v14
  v21 = cmp.ult v20, v13
{before}  br v21, b5, b2
b2:
{rest}b5 cold:
{cold}b9:
  ret
}}
"
        ))
        .unwrap_or_else(|e| panic!("{e:?}\n{rest}"));
        let mut now = m.clone();
        let names: Vec<String> = m.decls.iter().map(|d| d.name.clone()).collect();
        let f = now.bodies.iter_mut().flatten().next().unwrap();
        f.sig.params[1].deref = 12;
        let before = f.blocks.len();
        super::ask_at_the_very_end(&names, &[], f);
        let f = now.bodies[FuncId(m.decls.iter().position(|d| d.name == "main").unwrap() as u32)].as_ref().unwrap();
        verify::function(&now, f).unwrap_or_else(|e| panic!("{e:?}\n{now}"));
        let is_sum = |v: Value| matches!(f.def_inst(v), Some(Inst::Bin(..)));
        let is_asked = |b: &Block| matches!(f.blocks[*b].term, Term::Br { cond, .. } if matches!(f.def_inst(cond), Some(Inst::Cmp(Cc::Ult, s, p)) if is_sum(s) && !is_sum(p)));
        let asks: Vec<Block> = f.blocks.ids().filter(|b| !f.blocks[*b].cold && is_asked(b)).collect();
        let [b] = asks[..] else { panic!("{rest}{now}") };
        b.0 as usize >= before
    }

    #[test]
    fn only_a_question_that_nothing_rests_on_is_asked_at_the_end() {
        let cold = "  call @gpu.trouble(v5)\n  ret\n";
        let part = "  v40 = zext.i64 v13\n  v41 = addr v11 + v40 * 4 + 0\n  v42 = load.i32 v41 + 0 align 4\n";
        let whole = "  v40 = zext.i64 v20\n  v41 = addr v11 + v40 * 4 + 0\n  v42 = load.i32 v41 + 0 align 4\n";
        let to = "  v40 = zext.i64 v14\n  v41 = addr v12 + v40 * 4 + 0\n  store v5, v41 + 0 align 4\n";
        let own = "  v42 = load.i32 v31 + 4 align 4\n";
        let two = "  v43 = cmp.eq v20, v5\n  br v43, b3, b4\nb3:\n  store v5, v31 + 4 align 4\n  jump b4\nb4:\n";
        let asks = "  v43 = cmp.ult v3, v4\n  br v43, b6, b3\nb3:\n";
        let turns = "  jump b3(v6)\nb3(v44: i32):\n  v45 = add v44, v5\n  v46 = cmp.ult v45, v20\n  br v46, b3(v45), b4\nb4:\n";
        let out = "  v43 = cmp.eq v20, v5\n  br v43, b3, b4\nb3:\n  ret\nb4:\n";
        let far = "  v43 = cmp.eq v20, v5\n  br v43, b9, b4\nb4:\n";
        let again = "  v47 = cmp.ult v20, v14\n  br v47, b6, b2\nb6 cold:\n  call @gpu.trouble(v5)\n  ret\n";
        let cases = [
            (format!("{PUT}{LEAVES}"), cold, true),
            (format!("{own}{PUT}{LEAVES}"), cold, true),
            (format!("{two}{PUT}{LEAVES}"), cold, true),
            (format!("{out}{PUT}{LEAVES}"), cold, true),
            (format!("{far}{PUT}{LEAVES}"), cold, true),
            (format!("{PUT}{LEAVES}"), again, true),
            (format!("{part}{PUT}{LEAVES}"), cold, false),
            (format!("{whole}{PUT}{LEAVES}"), cold, false),
            (format!("{to}{LEAVES}"), cold, false),
            (format!("{turns}{PUT}{LEAVES}"), cold, false),
            (format!("{asks}{PUT}{LEAVES}b6 cold:\n  call @gpu.trouble(v6)\n  ret\n"), cold, false),
            (format!("{PUT}  v48 = armw.add v31, v5 seqcst\n{LEAVES}"), cold, false),
            (format!("  v48 = armw.add v31, v5 seqcst\n{PUT}{LEAVES}"), cold, false),
            (format!("{PUT}  call @gpu.meet(v12)\n{LEAVES}"), cold, false),
            (format!("  store v20, v31 + 0 align 4 volatile\n{LEAVES}"), cold, false),
            (format!("  v42 = load.i32 v31 + 0 align 4 volatile\n{PUT}{LEAVES}"), cold, false),
            (format!("{PUT}{LEAVES}"), "  store v5, v12 + 0 align 4\n  ret\n", false),
            (format!("{PUT}{LEAVES}"), "  store v5, v12 + 0 align 4\n  call @gpu.trouble(v5)\n  ret\n", false),
            (format!("{PUT}{LEAVES}"), "  call @gpu.trouble(v5)\n  jump b2\n", false),
        ];
        for (rest, cold, is_moved) in cases {
            assert_eq!(is_asked_at_the_end(OWN, &rest, cold), is_moved, "{rest}{cold}");
        }
        let linked = "  v50 = cmp.ult v13, v3\n  v51 = cmp.ult v0, v4\n  v52 = and v50, v51\n  br v52, b7, b9\nb7:\n";
        assert!(!is_asked_at_the_end(&format!("{OWN}{linked}"), &format!("{PUT}{LEAVES}"), cold));
        let shared = "  v50 = cmp.ult v0, v4\n  br v50, b7, b8\nb7:\n";
        let to = |b8: &str| format!("  v43 = cmp.eq v20, v5\n  br v43, b8, b4\nb4:\n{PUT}{LEAVES}b8:\n{b8}{LEAVES}");
        assert!(is_asked_at_the_end(&format!("{OWN}{shared}"), &to(""), cold));
        assert!(!is_asked_at_the_end(&format!("{OWN}{shared}"), &to("  store v5, v31 + 0 align 4\n"), cold));
        let apart = linked.replace("v13, v3", "v0, v3");
        assert!(is_asked_at_the_end(&format!("{OWN}{apart}"), &format!("{PUT}{LEAVES}"), cold));
    }
}
