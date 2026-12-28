use crate::beside::tells;
use crate::sums::{leaves, settle_order, sum_past_the_end, sweep};
use dream_base::{FxHashSet, Span};
use dream_ir::cfg::Cfg;
use dream_ir::{BinOp, Block, CastOp, Cc, Def, Function, Inst, InstId, Term, Type, UnOp, Value};

const DEEPEST: usize = 4;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum By {
    Given(Value),
    Number(u32),
}

enum Part {
    Given(Value),
    Product { whole: Value, of: Value, by: By },
    Sum { whole: Value, a: Box<Part>, b: Box<Part> },
}

struct Asked<'a> {
    f: &'a Function,
    all: &'a [Value],
    own: &'a FxHashSet<InstId>,
    told: Vec<Value>,
}

fn product(f: &Function, v: Value) -> Option<(Value, By)> {
    if f.ty(v) != Type::I32 {
        return None;
    }
    let number = |v: Value| f.as_iconst(v).map(|k| k as u32);
    match f.def_inst(v)? {
        Inst::Bin(BinOp::Mul, a, b) => Some(match (number(a), number(b)) {
            (_, Some(k)) => (a, By::Number(k)),
            (Some(k), _) => (b, By::Number(k)),
            _ => (a, By::Given(b)),
        }),
        Inst::Bin(BinOp::Shl, a, b) => number(b).filter(|k| *k < 32).map(|k| (a, By::Number(1 << k))),
        _ => None,
    }
}

pub fn held(f: &Function, op: &Inst) -> Option<(Value, By)> {
    let Inst::Select(is_past, last, whole) = *op else { return None };
    let (of, by) = product(f, whole)?;
    (f.as_iconst(last).is_some_and(|k| k as u32 == u32::MAX) && is_past_the_last(f, is_past, of, by)).then_some((of, by))
}

fn high(f: &Function, v: Value, of: Value, by: By) -> bool {
    matches!(f.def_inst(v), Some(Inst::Bin(BinOp::UMulHi, a, b)) if [(a, b), (b, a)].into_iter().any(|(a, b)| a == of && match by {
        By::Given(k) => k == b,
        By::Number(k) => f.as_iconst(b).map(|b| b as u32) == Some(k),
    }))
}

fn is_past_the_last(f: &Function, v: Value, of: Value, by: By) -> bool {
    match f.def_inst(v) {
        Some(Inst::Cmp(Cc::Ugt, a, most)) if a == of => matches!(by, By::Number(k) if k != 0 && f.as_iconst(most).map(|m| m as u32) == Some(u32::MAX / k)),
        Some(Inst::Cmp(Cc::Ne, h, none)) => f.as_iconst(none) == Some(0) && high(f, h, of, by),
        _ => false,
    }
}

fn is_past_with_its_sum(f: &Function, v: Value, of: Value, by: By, sum: Value) -> bool {
    let Some(Inst::Cmp(Cc::Ne, both, none)) = f.def_inst(v) else { return false };
    let Some(Inst::Bin(BinOp::Add, a, b)) = f.def_inst(both) else { return false };
    let carries = |c: Value| matches!(f.def_inst(c), Some(Inst::Cast(CastOp::Zext, _, is)) if sum_past_the_end(f, is).is_some_and(|s| s.0 == sum));
    f.as_iconst(none) == Some(0) && [(a, b), (b, a)].into_iter().any(|(h, c)| high(f, h, of, by) && carries(c))
}

impl Asked<'_> {
    fn is_own(&self, v: Value) -> bool {
        matches!(self.f.values[v].def, Def::Inst(i, _) if self.own.contains(&i))
    }
    fn part(&mut self, v: Value, depth: usize) -> Part {
        let f = self.f;
        if depth == DEEPEST || !self.is_own(v) {
            return Part::Given(v);
        }
        if let Some((of, by)) = product(f, v)
            && let Some(told) = self.all.iter().copied().find(|t| is_past_the_last(f, *t, of, by))
        {
            self.told.push(told);
            return Part::Product { whole: v, of, by };
        }
        let Some(Inst::Bin(BinOp::Add, a, b)) = f.def_inst(v).filter(|_| f.ty(v) == Type::I32) else { return Part::Given(v) };
        if let Some(told) = self.all.iter().copied().find(|t| sum_past_the_end(f, *t).is_some_and(|s| s.0 == v)) {
            self.told.push(told);
            let (a, b) = (self.part(a, depth + 1), self.part(b, depth + 1));
            return Part::Sum { whole: v, a: a.into(), b: b.into() };
        }
        for (p, other) in [(a, b), (b, a)] {
            if let Some((of, by)) = product(f, p).filter(|_| self.is_own(p))
                && let Some(told) = self.all.iter().copied().find(|t| is_past_with_its_sum(f, *t, of, by, v))
            {
                self.told.push(told);
                let other = self.part(other, depth + 1);
                return Part::Sum { whole: v, a: Part::Product { whole: p, of, by }.into(), b: other.into() };
            }
        }
        Part::Given(v)
    }
}

fn end(f: &Function, v: Value) -> Option<Value> {
    match f.def_inst(v)? {
        Inst::Cmp(Cc::Ule, _, s) | Inst::Cmp(Cc::Uge, s, _) => Some(s),
        Inst::Cmp(Cc::Ugt, s, k) if f.as_iconst(k).is_some_and(|k| k as u32 != u32::MAX) => Some(s),
        _ => None,
    }
    .filter(|s| f.ty(*s) == Type::I32)
}

fn add(f: &mut Function, b: Block, op: Inst, ty: Type) -> Value {
    let i = f.make_inst(op, &[ty], Span::NONE);
    f.blocks[b].insts.push(i);
    f.insts[i].first
}

fn write(f: &mut Function, b: Block, p: &Part, now: &mut Vec<(Value, Value)>) -> Value {
    match p {
        Part::Given(v) => *v,
        Part::Product { whole, of, by } => {
            let most = |f: &mut Function, k: u32| add(f, b, Inst::Iconst(Type::I32, k as i32 as i64), Type::I32);
            let is_past = match *by {
                By::Number(k) if k != 0 => {
                    let most = most(f, u32::MAX / k);
                    add(f, b, Inst::Cmp(Cc::Ugt, *of, most), Type::B1)
                }
                _ => {
                    let by = match *by {
                        By::Given(v) => v,
                        By::Number(k) => most(f, k),
                    };
                    let high = add(f, b, Inst::Bin(BinOp::UMulHi, *of, by), Type::I32);
                    let none = most(f, 0);
                    add(f, b, Inst::Cmp(Cc::Ne, high, none), Type::B1)
                }
            };
            let last = most(f, u32::MAX);
            add(f, b, Inst::Select(is_past, last, *whole), Type::I32)
        }
        Part::Sum { whole, a, b: c } => {
            let (a, c) = if matches!(**a, Part::Product { .. }) { (c, a) } else { (a, c) };
            let (x, y) = (write(f, b, a, now), write(f, b, c, now));
            let room = add(f, b, Inst::Un(UnOp::Not, x), Type::I32);
            let part = add(f, b, Inst::Bin(BinOp::UMin, y, room), Type::I32);
            let sum = add(f, b, Inst::Bin(BinOp::Add, x, part), Type::I32);
            now.push((*whole, sum));
            sum
        }
    }
}

fn rests_only_in_numbers(f: &Function, b: Block, sums: &[Value]) -> bool {
    let mut rests: FxHashSet<Value> = sums.iter().copied().collect();
    for i in &f.blocks[b].insts {
        let mut is_any = false;
        f.operands(&f.insts[*i].op, |v| is_any |= rests.contains(&v));
        if is_any {
            if !f.insts[*i].op.is_pure() || f.insts[*i].op.may_ub() {
                return false;
            }
            rests.extend(f.insts[*i].results());
        }
    }
    true
}

fn wholes(p: &Part, out: &mut Vec<Value>) {
    if let Part::Sum { whole, a, b } = p {
        out.push(*whole);
        wholes(a, out);
        wholes(b, out);
    }
}

fn work_only_where_it_is_told(f: &mut Function, b: Block, cold: Block) {
    let mut is_hot: FxHashSet<Value> = FxHashSet::default();
    let mut cools: FxHashSet<Value> = FxHashSet::default();
    for to in f.blocks.ids().filter(|x| *x != b) {
        let all = if to == cold { &mut cools } else { &mut is_hot };
        f.blocks[to].insts.iter().for_each(|i| f.operands(&f.insts[*i].op, |v| _ = all.insert(v)));
        f.term_operands(&f.blocks[to].term, |v| _ = all.insert(v));
    }
    f.term_operands(&f.blocks[b].term, |v| _ = is_hot.insert(v));
    let (mut stay, mut go) = (vec![], vec![]);
    for i in std::mem::take(&mut f.blocks[b].insts).into_iter().rev() {
        let op = f.insts[i].op;
        let is_cold = op.is_pure() && !op.may_ub() && f.insts[i].results().all(|v| !is_hot.contains(&v)) && f.insts[i].results().any(|v| cools.contains(&v));
        let to = if is_cold { &mut cools } else { &mut is_hot };
        f.operands(&op, |v| _ = to.insert(v));
        if is_cold { go.push(i) } else { stay.push(i) }
    }
    stay.reverse();
    go.reverse();
    go.extend(std::mem::take(&mut f.blocks[cold].insts));
    f.blocks[b].insts = stay;
    f.blocks[cold].insts = go;
}

fn once(f: &mut Function, cfg: &Cfg, b: Block) -> bool {
    let Term::Br { cond, then, .. } = f.blocks[b].term else { return false };
    if !tells(f, then) || cfg.preds[then.block].len() != 1 {
        return false;
    }
    let all = leaves(f, cond);
    let own: FxHashSet<InstId> = f.blocks[b].insts.iter().copied().collect();
    let found = all.iter().find_map(|v| {
        let sum = end(f, *v)?;
        let mut asked = Asked { f, all: &all, own: &own, told: vec![] };
        let p = asked.part(sum, 0);
        matches!(p, Part::Sum { .. }).then_some((p, asked.told))
    });
    let Some((p, told)) = found else { return false };
    let mut raw = vec![];
    wholes(&p, &mut raw);
    if !rests_only_in_numbers(f, b, &raw) {
        return false;
    }
    let old = f.blocks[b].insts.clone();
    let mut now = vec![];
    write(f, b, &p, &mut now);
    let mut made: FxHashSet<InstId> = f.blocks[b].insts[old.len()..].iter().copied().collect();
    let mut left: Vec<Value> = vec![];
    let same = |v: Value| now.iter().find(|n| n.0 == v).map_or(v, |n| n.1);
    for v in all.iter().copied().filter(|v| !told.contains(v)) {
        let is_end = end(f, v).is_some_and(|s| raw.contains(&s));
        left.push(match f.def_inst(v) {
            Some(Inst::Cmp(c, x, y)) if is_end => {
                let v = add(f, b, Inst::Cmp(c, same(x), same(y)), Type::B1);
                if let Def::Inst(i, _) = f.values[v].def {
                    made.insert(i);
                }
                v
            }
            _ => v,
        });
    }
    let quick = left.into_iter().reduce(|x, y| add(f, b, Inst::Bin(BinOp::Or, x, y), Type::B1)).unwrap();
    let mut stays: FxHashSet<InstId> = made;
    let mut open: Vec<Value> = raw.iter().chain(&all).copied().collect();
    f.blocks[then.block].insts.iter().for_each(|i| f.operands(&f.insts[*i].op, |v| open.push(v)));
    while let Some(v) = open.pop() {
        if let Def::Inst(i, _) = f.values[v].def
            && own.contains(&i)
            && stays.insert(i)
        {
            f.operands(&f.insts[i].op, |v| open.push(v));
        }
    }
    for to in f.blocks.ids().filter(|x| *x != then.block).collect::<Vec<_>>() {
        for i in f.blocks[to].insts.clone() {
            if !stays.contains(&i) {
                f.map_operands(i, same);
            }
        }
        f.map_term_operands(to, same);
    }
    if let Term::Br { cond, .. } = &mut f.blocks[b].term {
        *cond = quick;
    }
    settle_order(f, b, &old);
    work_only_where_it_is_told(f, b, then.block);
    true
}

pub fn ask_a_place_once(f: &mut Function) {
    let cfg = Cfg::compute(f);
    let mut is_any = false;
    for &b in cfg.rpo.iter() {
        is_any |= once(f, &cfg, b);
    }
    if is_any {
        sweep(f);
    }
}

#[cfg(test)]
mod tests {
    use dream_ir::{BinOp, FuncId, Inst, parse::parse_module, verify};

    const SUM: &str = "  v20 = add v11, v12\n  v21 = cmp.ult v20, v11\n";
    const PRODUCT: &str = "  v20 = mul v10, v13\n  v21 = umulhi v10, v13\n  v22 = cmp.ne v21, v6\n  v23 = add v20, v12\n  v24 = cmp.ult v23, v12\n  v25 = or v22, v24\n";

    fn holds(body: &str, sum: &str) -> [usize; 2] {
        let text = format!(
            "declare @gpu.trouble(i32)
func @main(v0: i32, v1: ptr, v2: ptr) {{
b0:
  v3 = load.i32 v1 + 0 align 4
  v6 = iconst.i32 0
  v10 = load.i32 v1 + 4 align 4
  v11 = load.i32 v1 + 8 align 4
  v12 = load.i32 v1 + 12 align 4
  v13 = load.i32 v1 + 16 align 4
{body}  br v40, b1, b2
b1:
  v41 = iconst.i32 1
  call @gpu.trouble(v41)
  ret
b2:
  v42 = zext.i64 {sum}
  v43 = addr v2 + v42 * 4 + 0
  store v3, v43 + 0 align 4
  ret
}}"
        );
        let mut m = parse_module(&text).unwrap_or_else(|e| panic!("{e:?}\n{text}"));
        let id = m.find("main").unwrap_or(FuncId(1));
        let mut f = m.bodies[id].take().unwrap();
        let tells = f.blocks.ids().find(|b| f.blocks[*b].insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Call(..)))).unwrap();
        f.blocks[tells].cold = true;
        super::ask_a_place_once(&mut f);
        let count = |is: fn(&Inst) -> bool| f.blocks.iter().flat_map(|b| &b.insts).filter(|i| is(&f.insts[**i].op)).count();
        let all = [count(|op| matches!(op, Inst::Bin(BinOp::UMin, ..))), count(|op| matches!(op, Inst::Select(..)))];
        verify::function(&m, &f).unwrap_or_else(|e| panic!("{e:?}\n{text}"));
        all
    }

    #[test]
    fn a_place_is_asked_once_only_where_every_part_of_it_was_asked() {
        let end = |of: &str, asked: &str| format!("  v39 = cmp.ule v3, {of}\n  v40 = or {asked}, v39\n");
        let last = |cc: &str, k: i32| format!("  v38 = iconst.i32 {k}\n  v39 = cmp.{cc} v20, v38\n  v40 = or v21, v39\n");
        assert_eq!(holds(&(SUM.to_string() + &end("v20", "v21")), "v20"), [1, 0]);
        assert_eq!(holds(&(PRODUCT.to_string() + &end("v23", "v25")), "v23"), [1, 1]);
        assert_eq!(holds(&(SUM.to_string() + &last("ugt", -2)), "v20"), [1, 0]);
        assert_eq!(holds(&(SUM.to_string() + &last("ugt", -1)), "v20"), [0, 0]);
        assert_eq!(holds(&(SUM.to_string() + "  v39 = cmp.ult v3, v20\n  v40 = or v21, v39\n"), "v20"), [0, 0]);
        assert_eq!(holds(&(SUM.to_string() + "  v39 = cmp.ule v3, v20\n  v40 = or v39, v39\n"), "v20"), [0, 0]);
        let reads = "  v30 = zext.i64 v20\n  v31 = addr v2 + v30 * 4 + 0\n  v32 = load.i32 v31 + 0 align 4\n  store v32, v2 + 0 align 4\n";
        assert_eq!(holds(&(SUM.to_string() + reads + &end("v20", "v21")), "v20"), [0, 0]);
        let told = |body: &str| body.replace("  v23 = add v20, v12", "  v28 = mul v10, v11\n  v23 = add v28, v12") + &end("v23", "v25");
        assert_eq!(holds(&told(PRODUCT), "v23"), [1, 0]);
        let long = |high: &str| format!("  v20 = mul v10, v13\n  v21 = umulhi {high}, v13\n  v23 = add v20, v12\n  v24 = cmp.ult v23, v20\n  v25 = zext.i32 v24\n  v26 = add v21, v25\n  v27 = cmp.ne v26, v6\n") + &end("v23", "v27");
        assert_eq!(holds(&long("v10"), "v23"), [1, 1]);
        assert_eq!(holds(&long("v11"), "v23"), [0, 0]);
    }
}
