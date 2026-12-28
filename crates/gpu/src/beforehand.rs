use crate::Count;
use dream_base::FxHashSet;
use dream_ir::cfg::Cfg;
use dream_ir::{BinOp, Block, CastOp, Cc, Def, Function, Inst, InstId, Term, Type, UnOp, Value};

fn told(f: &Function, cond: Value, is: bool, all: &mut Vec<(Cc, Value, Value)>) {
    match f.def_inst(cond) {
        Some(Inst::Cmp(cc, a, b)) => all.push((if is { cc } else { cc.negate() }, a, b)),
        Some(Inst::Bin(o, a, b)) if o == if is { BinOp::And } else { BinOp::Or } => {
            told(f, a, is, all);
            told(f, b, is, all);
        }
        Some(Inst::Un(UnOp::Not, a)) => told(f, a, !is, all),
        Some(Inst::Bin(BinOp::Xor, a, b)) if f.as_iconst(b).is_some_and(|k| k & 1 != 0) => told(f, a, !is, all),
        _ => {}
    }
}

fn product(f: &Function, v: Value) -> Option<(Value, u32)> {
    let k = |v: Value| f.as_iconst(v).map(|k| k as u32);
    match f.def_inst(v)? {
        Inst::Bin(BinOp::Mul, a, b) => k(b).map(|k| (a, k)).or_else(|| k(a).map(|k| (b, k))),
        Inst::Bin(BinOp::Shl, a, b) => k(b).filter(|k| *k < 32).map(|k| (a, 1 << k)),
        _ => None,
    }
}

struct Known<'a> {
    f: &'a Function,
    all: Vec<(Cc, Value, Value)>,
}

impl Known<'_> {
    fn is_less(&self, x: Value, y: Value) -> bool {
        self.all.iter().any(|(cc, a, b)| *cc == Cc::Ult && (*a, *b) == (x, y) || *cc == Cc::Ugt && (*a, *b) == (y, x))
    }
    fn is_at_least(&self, x: Value, y: Value) -> bool {
        self.all.iter().any(|(cc, a, b)| *cc == Cc::Uge && (*a, *b) == (x, y) || *cc == Cc::Ule && (*a, *b) == (y, x))
    }
    fn most(&self, x: Value) -> Option<u32> {
        let k = |v: Value| self.f.as_iconst(v).map(|k| k as u32);
        let of = |(cc, a, b): &(Cc, Value, Value)| match cc {
            Cc::Ule if *a == x => k(*b),
            Cc::Uge if *b == x => k(*a),
            Cc::Ult if *a == x => k(*b)?.checked_sub(1),
            Cc::Ugt if *b == x => k(*a)?.checked_sub(1),
            _ => None,
        };
        self.all.iter().filter_map(of).min()
    }
    fn plus(&self, v: Value) -> Option<(Value, u32)> {
        let Some(Inst::Bin(BinOp::Add, a, b)) = self.f.def_inst(v) else { return None };
        self.f.as_iconst(b).map(|k| (a, k as u32)).or_else(|| self.f.as_iconst(a).map(|k| (b, k as u32)))
    }
    fn is_up_to(&self, x: Value, most: Value) -> bool {
        x == most || self.plus(most).is_some_and(|(end, k)| k == u32::MAX && self.is_less(x, end))
    }
    fn is_product(&self, v: Value, x: Value, times: u32) -> bool {
        if times == 1 {
            return self.is_up_to(x, v);
        }
        product(self.f, v).is_some_and(|(most, by)| by == times && self.is_up_to(x, most) && self.most(most).is_some_and(|m| m <= u32::MAX / times))
    }
    fn lies_below(&self, x: Value, times: u32, more: u32, asked: Value) -> bool {
        more == 0 && self.is_product(asked, x, times) || self.plus(asked).is_some_and(|(v, k)| k >= more && self.is_at_least(asked, v) && self.is_product(v, x, times))
    }
}

fn is_count_of(f: &Function, v: Value, c: &Count) -> bool {
    let Some(Inst::Load(Type::I32, mut p, off, _)) = f.def_inst(v) else { return false };
    let mut at = off as i64;
    while let Some(Inst::Addr { base, index, disp, .. }) = f.def_inst(p) {
        if !index.is_none() {
            return false;
        }
        at += disp as i64;
        p = base;
    }
    f.values[p].def == Def::Param(Function::ENTRY, c.given) && at == c.at as i64
}

fn is_covered(k: &Known, ty: Type, p: Value, off: i32, counts: &[Count]) -> bool {
    let f = k.f;
    let Some(Inst::Addr { base, mut index, scale, disp }) = f.def_inst(p) else { return false };
    let Some(c) = counts.iter().find(|c| f.values[base].def == Def::Param(Function::ENTRY, c.buffer)) else { return false };
    let (size, first) = (c.size, off as i64 + disp as i64);
    if index.is_none() || size == 0 || scale as u32 % size != 0 || scale as u32 == 0 || first < 0 || first > i32::MAX as i64 {
        return false;
    }
    while let Some(Inst::Cast(CastOp::Zext, _, x)) = f.def_inst(index) {
        index = x;
    }
    if f.ty(index) != Type::I32 {
        return false;
    }
    let step = scale as u32 / size;
    let (own, more) = k.plus(index).unwrap_or((index, 0));
    let whole = [Some((index, 1, 0)), Some((own, 1, more)), product(f, own).map(|(x, by)| (x, by, more))];
    whole.into_iter().flatten().any(|(x, by, more)| {
        let last = (more as u64 * scale as u64 + first as u64 + ty.bytes() as u64 - 1) / size as u64;
        let (Some(times), Ok(last)) = (step.checked_mul(by).filter(|t| *t > 0), u32::try_from(last)) else { return false };
        k.all.iter().any(|(cc, a, b)| match cc {
            Cc::Ult => is_count_of(f, *b, c) && k.lies_below(x, times, last, *a),
            Cc::Ugt => is_count_of(f, *a, c) && k.lies_below(x, times, last, *b),
            _ => false,
        })
    })
}

pub fn asked_beforehand(f: &Function, cfg: &Cfg, counts: &[Count], is_kept: &dyn Fn(Block) -> bool) -> FxHashSet<InstId> {
    let mut found = FxHashSet::default();
    if counts.is_empty() {
        return found;
    }
    let mut ways = vec![];
    for &b in cfg.rpo.iter().filter(|b| is_kept(**b)) {
        let Term::Br { cond, then, els, .. } = f.blocks[b].term else { continue };
        if then.block != els.block {
            ways.extend([(then.block, cond, true), (els.block, cond, false)].into_iter().filter(|w| cfg.preds[w.0].len() == 1));
        }
    }
    for &b in &cfg.rpo {
        let mut known = Known { f, all: vec![] };
        for (_, cond, is) in ways.iter().filter(|w| cfg.dominates(w.0, b)) {
            told(f, *cond, *is, &mut known.all);
        }
        found.extend(f.blocks[b].insts.iter().filter(|i| matches!(f.insts[**i].op, Inst::Load(ty, p, off, _) if is_covered(&known, ty, p, off, counts))));
    }
    found
}

#[cfg(test)]
mod tests {
    use crate::Count;
    use dream_ir::cfg::Cfg;
    use dream_ir::{FuncId, parse::parse_module, verify};

    #[test]
    fn only_what_the_question_covers_is_known() {
        let first = "v20 = add v2, v7\n  v21 = cmp.ugt v20, v9\n  v22 = mul v20, v8\n  v23 = add v22, v6\n  v24 = cmp.ult v23, v22\n  v25 = cmp.ult v23, v3\n  v26 = or v21, v24";
        let cases = [
            (first, "v27 = not v26\n  v28 = and v25, v27", "b2, b3", 3),
            (first, "v27 = xor v26, v10\n  v28 = and v27, v25", "b2, b3", 3),
            (first, "v27 = not v25\n  v28 = or v26, v27", "b3, b2", 3),
            (first, "v27 = and v25, v26\n  v28 = not v27", "b2, b3", 0),
            (first, "v27 = not v25\n  v28 = and v26, v27", "b2, b3", 0),
            (first, "v27 = not v26\n  v28 = or v25, v27", "b2, b3", 0),
            (first, "v27 = not v26\n  v28 = and v25, v27", "b3, b2", 0),
            (first, "v27 = not v21\n  v28 = and v25, v27", "b2, b3", 0),
            (first, "v27 = not v24\n  v28 = and v25, v27", "b2, b3", 0),
            (first, "v27 = not v26\n  v29 = cmp.ule v23, v3\n  v28 = and v29, v27", "b2, b3", 0),
            (first, "v27 = not v26\n  v29 = cmp.ult v23, v4\n  v28 = and v29, v27", "b2, b3", 0),
            (first, "v27 = not v26\n  v29 = cmp.ugt v3, v23\n  v28 = and v29, v27", "b2, b3", 3),
            ("v23 = mul v0, v8", "v29 = cmp.ule v0, v9\n  v30 = cmp.ult v23, v3\n  v28 = and v29, v30", "b2, b3", 1),
            ("v22 = mul v0, v8\n  v23 = add v22, v5", "v29 = cmp.ule v0, v9\n  v30 = cmp.ult v23, v3\n  v31 = cmp.uge v23, v22\n  v32 = and v29, v30\n  v28 = and v31, v32", "b2, b3", 2),
            ("v23 = mul v0, v8", "v28 = cmp.ult v23, v3", "b2, b3", 0),
        ];
        for (made, question, ways, covers) in cases {
            let m = parse_module(&format!("func @main(v0: i32, v1: ptr, v11: ptr) {{
b0:
  v2 = load.i32 v1 + 0 align 4
  v3 = load.i32 v1 + 4 align 4
  v4 = load.i32 v1 + 8 align 4
  v5 = iconst.i32 1
  v6 = iconst.i32 2
  v7 = iconst.i32 -1
  v8 = iconst.i32 3
  v9 = iconst.i32 1431655765
  v10 = iconst.b1 1
  v12 = cmp.ult v0, v2
  br v12, b1, b3
b1:
  {made}
  {question}
  br v28, {ways}
b2:
  v40 = zext.i64 v0
  v41 = addr v11 + v40 * 12 + 0
  v42 = load.i32 v41 + 0 align 4
  v43 = load.i32 v41 + 4 align 4
  v44 = mul v0, v8
  v45 = add v44, v6
  v46 = zext.i64 v45
  v47 = addr v11 + v46 * 4 + 0
  v48 = load.i32 v47 + 0 align 4
  v49 = load.i32 v47 + 4 align 4
  store v42, v1 + 12 align 4
  store v43, v1 + 16 align 4
  store v48, v1 + 20 align 4
  store v49, v1 + 24 align 4
  ret
b3:
  ret
}}
")).unwrap();
            let f = m.bodies[FuncId(0)].as_ref().unwrap();
            verify::function(&m, f).unwrap();
            let found = super::asked_beforehand(f, &Cfg::compute(f), &[Count { buffer: 2, given: 1, at: 4, size: 4 }], &|_| true);
            assert_eq!(found.len(), covers, "{made}\n  {question}, {ways}");
        }
    }
}
