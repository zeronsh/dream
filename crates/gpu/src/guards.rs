use crate::Ready;
use crate::beside::tells;
use crate::doubts::is_quiet;
use dream_ir::cfg::{Cfg, Loop, Loops};
use dream_ir::{BinOp, Block, Builder, Cc, Function, Inst, Target, Term, Type, Value};

const MOST: usize = 24;

struct Plan {
    asks: Block,
    cond: Value,
    is_then: bool,
    enters: Block,
    pre: Block,
    flag: Option<usize>,
}

fn same(f: &Function, x: Value, y: Value) -> bool {
    x == y || f.ty(x) == f.ty(y) && f.as_iconst(x).is_some() && f.as_iconst(x) == f.as_iconst(y)
}

fn is_the_same_question(f: &Function, asked: (Cc, Value, Value), first: (Cc, Value, Value)) -> bool {
    let ((own, x, y), (cc, init, limit)) = (asked, first);
    let is_nothing = |v: Value| f.as_iconst(v) == Some(0);
    own == cc && same(f, x, init) && same(f, y, limit)
        || own.swap() == cc && same(f, y, init) && same(f, x, limit)
        || is_nothing(init) && cc == Cc::Ult && own == Cc::Ne && (x == limit && is_nothing(y) || y == limit && is_nothing(x))
}

fn walked(f: &Function, start: Target, mut known: Vec<(Value, Value)>, flag: Option<Value>) -> Vec<(Block, Vec<Value>)> {
    let mut way: Vec<(Block, Vec<Value>)> = vec![];
    let mut t = start;
    loop {
        let args: Vec<Value> = f.vals[t.args].iter().map(|v| known.iter().rev().find(|k| k.0 == *v).map_or(*v, |k| k.1)).collect();
        if way.iter().any(|w| w.0 == t.block) {
            return way;
        }
        let b = &f.blocks[t.block];
        known.extend(b.params.iter().copied().zip(args.iter().copied()));
        way.push((t.block, args));
        t = match b.term {
            Term::Jump(t) if b.insts.is_empty() => t,
            Term::Br { cond, then, els, .. } if b.insts.is_empty() && Some(cond) == flag && tells(f, then) => els,
            _ => return way,
        };
    }
}

fn plan(names: &[String], own: &[(u32, Ready)], f: &Function, cfg: &Cfg, l: &Loop) -> Option<Plan> {
    let has = |b: Block| l.blocks.contains(&b);
    let head = l.header;
    let outside: Vec<Block> = cfg.preds[head].iter().copied().filter(|b| !has(*b)).collect();
    let [pre] = outside[..] else { return None };
    let Term::Jump(first) = f.blocks[pre].term else { return None };
    let (mut enters, mut many) = (pre, 0);
    let (asks, asked, then, els) = loop {
        let b = &f.blocks[enters];
        many += b.insts.len();
        if !b.params.is_empty() || many > MOST || !b.insts.iter().all(|i| is_quiet(names, own, &f.insts[*i].op)) {
            return None;
        }
        let [from] = cfg.preds[enters][..] else { return None };
        match f.blocks[from].term {
            Term::Jump(_) => enters = from,
            Term::Br { cond, then, els, .. } if then.block != els.block => break (from, cond, then, els),
            _ => return None,
        }
    };
    let is_then = then.block == enters;
    let other = if is_then { els } else { then };
    let Inst::Cmp(cc, x, y) = f.def_inst(asked)? else { return None };
    let question = (if is_then { cc } else { cc.negate() }, x, y);

    let Term::Br { cond, then, els, .. } = f.blocks[head].term else { return None };
    let is_out = !has(then.block);
    if is_out == !has(els.block) || !f.blocks[head].insts.iter().all(|i| is_quiet(names, own, &f.insts[*i].op)) {
        return None;
    }
    let place = |v: Value| f.blocks[head].params.iter().position(|p| *p == v);
    let (ends, flag) = match f.def_inst(cond)? {
        Inst::Bin(BinOp::Or, a, b) if is_out => [(a, b), (b, a)].into_iter().find_map(|(a, b)| Some((a, Some(place(b)?))))?,
        _ => (cond, None),
    };
    let Inst::Cmp(cc, x, y) = f.def_inst(ends)? else { return None };
    let given = |v: Value| place(v).map_or(v, |k| f.vals[first.args][k]);
    let goes_on = (if is_out { cc.negate() } else { cc }, given(x), given(y));
    if !is_the_same_question(f, question, goes_on) {
        return None;
    }
    let mut known: Vec<(Value, Value)> = f.blocks[head].params.iter().copied().zip(f.vals[first.args].iter().copied()).collect();
    flag.map(|k| known.remove(k));
    let mine = walked(f, if is_out { then } else { els }, known, flag.map(|k| f.blocks[head].params[k]));
    let theirs = walked(f, other, vec![], None);
    let (args, others) = theirs.iter().find_map(|(b, args)| Some((args, &mine.iter().find(|m| m.0 == *b)?.1)))?;
    args.iter().zip(others).all(|(x, y)| same(f, *x, *y)).then_some(Plan { asks, cond: asked, is_then, enters, pre, flag })
}

fn carry(f: &mut Function, p: Plan) {
    f.blocks[p.asks].term = Term::Jump(Target { block: p.enters, args: Default::default() });
    let Some(k) = p.flag else { return };
    let Term::Jump(first) = std::mem::replace(&mut f.blocks[p.pre].term, Term::None) else { unreachable!() };
    let mut given = f.vals[first.args].to_vec();
    if f.as_iconst(given[k]) != Some(0) {
        let mut b = Builder::at(f, p.pre);
        let is_any = if p.is_then {
            p.cond
        } else {
            let one = b.iconst(Type::B1, 1);
            b.bin(BinOp::Xor, p.cond, one)
        };
        given[k] = b.bin(BinOp::And, given[k], is_any);
    }
    let args = f.vals.extend(given);
    f.blocks[p.pre].term = Term::Jump(Target { block: first.block, args });
}

pub fn let_the_loop_ask_first(names: &[String], own: &[(u32, Ready)], f: &mut Function) {
    let mut done: Vec<Block> = vec![];
    loop {
        let cfg = Cfg::compute(f);
        let loops = Loops::compute(f, &cfg);
        let Some(l) = loops.loops.iter().find(|l| !done.contains(&l.header)) else { return };
        done.push(l.header);
        if let Some(p) = plan(names, own, f, &cfg, l) {
            carry(f, p);
        }
    }
}

#[cfg(test)]
mod tests {
    use dream_ir::{Block, FuncId, Term, parse::parse_module, verify};

    #[test]
    fn only_the_first_question_of_a_loop_is_left_to_it() {
        let cases = [
            ("ne v2, v5", "b1, b9(v3, v5)", "", true),
            ("eq v2, v5", "b9(v3, v5), b1", "", true),
            ("ult v5, v2", "b1, b8", "", true),
            ("ugt v2, v5", "b1, b8", "v30 = mul v3, v4", true),
            ("eq v2, v5", "b1, b9(v3, v5)", "", false),
            ("ult v2, v5", "b1, b8", "", false),
            ("ne v4, v5", "b1, b9(v3, v5)", "", false),
            ("ne v3, v5", "b1, b8", "", false),
            ("ne v2, v3", "b1, b8", "", false),
            ("ne v2, v5", "b1, b9(v4, v5)", "", false),
            ("ne v2, v5", "b1, b9(v3, v3)", "", false),
            ("ne v2, v5", "b1, b7", "", false),
            ("ne v2, v5", "b1, b8", "store v3, v1 + 4 align 4", false),
            ("ne v2, v5", "b1, b8", "v30 = load.i32 v1 + 4 align 4", false),
            ("ne v2, v5", "b1, b8", "v30 = udiv v3, v4", false),
        ];
        for (question, ways, work, is_left) in cases {
            let mut m = parse_module(&format!("func @main(v0: ptr, v1: ptr) {{
b0:
  v2 = load.i32 v0 + 0 align 4
  v3 = load.i32 v0 + 4 align 4
  v4 = load.i32 v0 + 8 align 4
  v5 = iconst.i32 0
  v6 = iconst.i32 1
  v7 = cmp.{question}
  br v7, {ways}
b1:
  {work}
  jump b2
b2:
  jump b3(v5, v3)
b3(v10: i32, v11: i32):
  v12 = cmp.ult v10, v2
  br v12, b4, b5
b4:
  v13 = add v10, v6
  v14 = add v11, v13
  jump b3(v13, v14)
b5:
  jump b9(v11, v5)
b7:
  store v4, v1 + 8 align 4
  jump b9(v3, v5)
b8:
  jump b9(v3, v5)
b9(v20: i32, v21: i32):
  store v20, v1 + 0 align 4
  store v21, v1 + 12 align 4
  ret
}}
")).unwrap();
            let mut f = m.bodies[FuncId(0)].take().unwrap();
            super::let_the_loop_ask_first(&[], &[], &mut f);
            assert_eq!(matches!(f.blocks[Block(0)].term, Term::Jump(_)), is_left, "{question}, {ways}, {work}");
            verify::function(&m, &f).unwrap();
        }
    }
}
