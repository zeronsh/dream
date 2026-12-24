use super::Costs;
use crate::loops::alias::{Access, Alias, Loc};
use crate::loops::checks::covers;
use crate::loops::edit::*;
use crate::loops::known::Known;
use crate::loops::licm::speculative;
use crate::loops::scev::{Nest, Scev};
use dream_base::{List, Span};
use dream_cpu::Cpu;
use dream_ir::cfg::LoopId;
use dream_ir::*;

const MOST_ARMS: usize = 8;
const MOST_KEYS: usize = 16;
const MOST_STEPS: usize = 32;
const MOST_FIELDS: i64 = 4;
const WORDS: [Type; 2] = [Type::I32, Type::I64];

struct Field {
    load: InstId,
    block: Block,
    word: Type,
    within: i64,
}

struct Work {
    header: Block,
    pre: Block,
    switches: Vec<Block>,
    forks: Vec<Block>,
    fields: Vec<Field>,
}

pub fn spread(f: &mut Function, known: &mut Known, m: &Module, cpu: &Cpu) -> bool {
    let n = known.nest(f);
    let work = candidates(f, &n, m);
    let mut changed = false;
    for w in work {
        let mut trial = f.clone();
        let words: Vec<(Value, Value)> = w.fields.iter().filter_map(|x| read_whole(&mut trial, w.pre, x)).collect();
        if !w.switches.iter().all(|b| ask_in_turn(&mut trial, w.pre, *b, &words)) {
            continue;
        }
        for b in &w.forks {
            choose_at(&mut trial, *b);
        }
        let Some(cycles) = Costs::new(&trial, Known::default().nest(&trial), m).cycles(cpu, w.header) else { continue };
        if w.switches.is_empty() && Costs::new(f, Known::default().nest(f), m).cycles(cpu, w.header).is_some_and(|before| before <= cycles) {
            continue;
        }
        *f = trial;
        changed = true;
    }
    if changed {
        known.blocks();
    }
    changed
}

fn candidates(f: &Function, n: &Nest, m: &Module) -> Vec<Work> {
    let mut out = vec![];
    let mut alias = None;
    let mut s = Scev::new(f, n);
    for l in n.loops.loops.ids() {
        let Some(shape) = n.shape[l].as_ref().filter(|x| x.innermost && !n.cold.contains(x.header.0 as usize)) else { continue };
        let blocks = &n.loops.loops[l].blocks;
        let switches: Vec<Block> = blocks.iter().copied().filter(|b| matches!(f.blocks[*b].term, Term::Switch { .. })).collect();
        let forks: Vec<Block> = blocks.iter().copied().filter(|b| matches!(f.blocks[*b].term, Term::Br { then, els, .. } if then.block == els.block)).collect();
        let narrow = blocks.iter().flat_map(|b| &f.blocks[*b].insts).any(|i| matches!(f.insts[*i].op, Inst::Load(Type::I8 | Type::I16, ..)));
        if switches.iter().any(|b| matches!(f.blocks[*b].term, Term::Switch { val, .. } if waits_for_the_last_turn(&mut s, l, shape.header, val))) {
            continue;
        }
        let mut fields = vec![];
        if narrow {
            let alias = alias.get_or_insert_with(|| Alias::new(f, n, m));
            alias.depth = n.loops.loops[l].depth;
            s.focus(l);
            fields = fields_of_words(&mut s, alias, l);
        }
        if !switches.is_empty() || !forks.is_empty() || !fields.is_empty() {
            out.push(Work { header: shape.header, pre: shape.pre, switches, forks, fields });
        }
    }
    out
}

fn waits_for_the_last_turn(s: &mut Scev, l: LoopId, header: Block, asked: Value) -> bool {
    let (f, n) = (s.f, s.n);
    let (mut seen, mut left) = (vec![asked], vec![asked]);
    while let Some(v) = left.pop() {
        match f.values[v].def {
            Def::Param(b, _) if b == header => {
                s.focus(l);
                if s.poly(v).split_iter(l).is_none_or(|(rest, step)| !n.invariant(l, &rest) || !n.invariant(l, &step)) {
                    return true;
                }
            }
            Def::Inst(i, _) if n.defined_in(l, v) && seen.len() < MOST_STEPS => f.operands(&f.insts[i].op, |v| {
                if !seen.contains(&v) {
                    seen.push(v);
                    left.push(v);
                }
            }),
            _ => {}
        }
    }
    false
}

fn fields_of_words(s: &mut Scev, alias: &Alias, l: LoopId) -> Vec<Field> {
    let (f, n) = (s.f, s.n);
    let shape = n.shape[l].as_ref().unwrap();
    let Some(trip) = shape.exits.iter().filter_map(|e| s.exit_trip(l, e.0)).next() else { return vec![] };
    let mut seen: Vec<(InstId, Block, Type, i32, Loc, i64)> = vec![];
    for &b in &n.loops.loops[l].blocks {
        for &i in &f.blocks[b].insts {
            let Inst::Load(ty, ptr, off, mem) = f.insts[i].op else { continue };
            if mem.has(Mem::VOLATILE | Mem::NONTEMPORAL) || !ty.is_int() || ty.is_vector() || ty == Type::B1 {
                continue;
            }
            let a = Access { ptr, off, size: Some(ty.bytes() as u64), alias: mem.alias, apart: mem.has(Mem::APART), kind: 0, invariant: mem.has(Mem::INVARIANT), write: false };
            let loc = alias.loc(s, &a);
            let Some((rest, stride)) = loc.addr.split_iter(l).filter(|(rest, _)| n.invariant(l, rest)).and_then(|(rest, step)| Some((rest, step.as_const()?))) else { continue };
            seen.push((i, b, ty, off, Loc { addr: rest, ..loc }, stride));
        }
    }
    let mut out = vec![];
    for &(load, block, ty, off, loc, stride) in &seen {
        let size = ty.bytes() as i64;
        if size > 2 || stride <= 0 || stride % size == 0 && stride / size <= MOST_FIELDS {
            continue;
        }
        let fits = |word: Type| stride % word.bytes() as i64 == 0 && stride / word.bytes() as i64 <= MOST_FIELDS;
        let beside = seen.iter().filter(|o| o.5 == stride && fits(o.2) && o.2.bytes() >= 4).find_map(|o| Some((o.2, loc.addr.distance_from(&o.4.addr, f.pointer().scalar_bits())?)));
        let Some((word, within)) = beside.or_else(|| Some((WORDS.into_iter().find(|w| fits(*w))?, off as i64))) else { continue };
        let within = within.rem_euclid(word.bytes() as i64);
        if within + size > word.bytes() as i64 {
            continue;
        }
        let first = Loc { addr: loc.addr.plus(-within), size: Some(word.bytes() as u64), ..loc };
        if covers(s, alias, l, &first, stride, &trip, word.bytes()).is_some() {
            out.push(Field { load, block, word, within });
        }
    }
    out
}

fn read_whole(f: &mut Function, pre: Block, x: &Field) -> Option<(Value, Value)> {
    let Inst::Load(ty, ptr, off, mem) = f.insts[x.load].op else { unreachable!() };
    let from = i32::try_from(off as i64 - x.within).ok()?;
    let span = f.blocks[x.block].term_span;
    let at = f.blocks[x.block].insts.iter().position(|i| *i == x.load).unwrap();
    let mem = Mem { align_log2: 0, ..speculative(mem) };
    let by = append(f, pre, Inst::Iconst(x.word, 8 * x.within), span);
    let part = append(f, pre, Inst::Iconst(x.word, (1 << ty.scalar_bits()) - 1), span);
    let mut e = Emit::new(f, span);
    let word = e.ins(Inst::Load(x.word, ptr, from, mem));
    let word = e.bin(BinOp::LShr, word, by);
    let own = e.ins(Inst::Bin(BinOp::And, word, part));
    let new = std::mem::take(&mut e.out);
    f.blocks[x.block].insts.splice(at..at, new);
    f.insts[x.load].op = Inst::Cast(CastOp::Trunc, ty, own);
    Some((f.insts[x.load].first, own))
}

fn ask_in_turn(f: &mut Function, pre: Block, b: Block, words: &[(Value, Value)]) -> bool {
    let Term::Switch { val, cases, default } = f.blocks[b].term else { return false };
    let cases = f.cases[cases].to_vec();
    let equal = |f: &Function, x: &Target, y: &Target| x.block == y.block && f.vals[x.args] == f.vals[y.args];
    let mut arms: Vec<(Vec<i64>, Target)> = vec![];
    for (key, to) in cases.iter().filter(|c| !equal(f, &c.1, &default)) {
        match arms.iter_mut().find(|a| equal(f, &a.1, to)) {
            Some(a) => a.0.push(*key),
            None => arms.push((vec![*key], *to)),
        }
    }
    if arms.is_empty() || arms.len() > MOST_ARMS || cases.len() > MOST_KEYS {
        return false;
    }
    let bits = f.ty(val).scalar_bits();
    let (val, own) = words.iter().find(|w| w.0 == val).map_or((val, u64::MAX), |w| (w.1, (1 << bits) - 1));
    let (ty, span, last) = (f.ty(val), f.blocks[b].term_span, arms.len() - 1);
    let mut at = b;
    for (k, (keys, mut to)) in arms.into_iter().enumerate() {
        let keys: Vec<Value> = keys.iter().map(|key| append(f, pre, Inst::Iconst(ty, wrap(ty, (*key as u64 & own) as i64)), span)).collect();
        let mut e = Emit::new(f, span);
        let tests: Vec<Value> = keys.iter().map(|key| e.ins(Inst::Cmp(Cc::Eq, val, *key))).collect();
        let cond = tests[1..].iter().fold(tests[0], |a, x| e.ins(Inst::Bin(BinOp::Or, a, *x)));
        e.append_to(at);
        if k == last && to.block == default.block {
            to = Target { block: passing(f, to, span), args: List::EMPTY };
        }
        let els = if k == last { default } else { Target { block: f.blocks.push(BlockData::default()), args: List::EMPTY } };
        f.blocks[at].term = Term::Br { cond, then: to, els, hint: Hint::None };
        f.blocks[at].term_span = span;
        at = els.block;
    }
    true
}

fn choose_at(f: &mut Function, b: Block) {
    let Term::Br { cond, then, els, .. } = f.blocks[b].term else { unreachable!() };
    let pairs: Vec<(Value, Value)> = f.vals[then.args].iter().copied().zip(f.vals[els.args].iter().copied()).collect();
    let span = f.blocks[b].term_span;
    let mut e = Emit::new(f, span);
    let args: Vec<Value> = pairs.into_iter().map(|(x, y)| if x == y { x } else { e.select(cond, x, y) }).collect();
    e.append_to(b);
    let args = f.vals.extend(args);
    f.blocks[b].term = Term::Jump(Target { block: then.block, args });
}

fn passing(f: &mut Function, to: Target, span: Span) -> Block {
    let b = f.blocks.push(BlockData::default());
    f.blocks[b].term = Term::Jump(to);
    f.blocks[b].term_span = span;
    b
}
