use crate::clone::Cloner;
use crate::pm::{Body, Change, Pass};
use dream_base::{FxHashMap, FxHashSet, IndexVec, List};
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::*;

pub const ASK_ONCE: Pass = Pass { name: "ask-for-the-stack-once", run };
pub const ASK_FIRST: Pass = Pass { name: "ask-for-the-stack-first", run: ask_first };
pub const NAME_THREAD_AGAIN: Pass = Pass { name: "name-the-thread-again", run: name_thread_again };

const WORDS: [i32; 2] = [8 * CURRENT_WORD, 8 * STACK_WORD];
const ON_OWN_STACK: &str = "std.task.on_own_stack";

struct Question {
    cond: Value,
    first: usize,
    loads: [InstId; 2],
    words: [Value; 2],
    away: Block,
}

struct Looks<'a> {
    m: &'a Module,
    f: &'a Function,
    escapes: bool,
}

impl Looks<'_> {
    fn is_thread(&self, v: Value) -> bool {
        matches!(self.f.def_inst(v), Some(Inst::ThreadPtr))
    }
    fn is_word(&self, v: Value, at: i32) -> bool {
        matches!(self.f.def_inst(v), Some(Inst::Load(Type::I64, p, off, m)) if off == at && !m.has(Mem::VOLATILE) && self.is_thread(p))
    }
    fn questions(&self, cfg: &Cfg) -> FxHashMap<Block, Question> {
        cfg.rpo.iter().filter_map(|b| Some((*b, self.question(cfg, *b)?))).collect()
    }
    fn question(&self, cfg: &Cfg, b: Block) -> Option<Question> {
        let f = self.f;
        let Term::Br { cond, then, els, .. } = f.blocks[b].term else { return None };
        let Some(Inst::Cmp(Cc::Ne, current, owner)) = f.def_inst(cond) else { return None };
        if !self.is_word(current, WORDS[0]) || !self.is_word(owner, WORDS[1]) || cfg.preds[then.block] != [b] || then.block == els.block {
            return None;
        }
        let insts = &f.blocks[b].insts;
        let place = |v: Value| insts.iter().position(|i| f.insts[*i].results().any(|r| r == v));
        let at = [place(current)?, place(owner)?];
        let first = at[0].min(at[1]);
        insts[first..].iter().all(|i| self.keeps(&f.insts[*i].op)).then_some(Question { cond, first, loads: at.map(|k| insts[k]), words: [current, owner], away: then.block })
    }
    fn leaves(&self, mut at: Value, off: i32, bytes: u32) -> bool {
        let (mut off, mut is_fixed) = (off as i64, true);
        while let Some(Inst::Addr { base, index, disp, .. }) = self.f.def_inst(at) {
            (at, off, is_fixed) = (base, off + disp as i64, is_fixed && index.is_none());
        }
        if let Some(Inst::Cast(CastOp::IntToPtr, _, sum)) = self.f.def_inst(at)
            && let Some(Inst::Bin(BinOp::Add, _, more)) = self.f.def_inst(sum)
        {
            is_fixed &= self.f.as_iconst(more).is_some();
        }
        match self.f.def_inst(at) {
            Some(Inst::SlotAddr(..)) => true,
            Some(Inst::ThreadPtr) => is_fixed && WORDS.iter().all(|w| off + bytes as i64 <= *w as i64 || off >= *w as i64 + 8),
            _ => !self.escapes && (!is_fixed || WORDS.iter().all(|w| off + bytes as i64 <= *w as i64 || off >= *w as i64 + 8)),
        }
    }
    fn is_elsewhere(&self, mut at: Value) -> bool {
        while let Some(Inst::Addr { base, .. }) = self.f.def_inst(at) {
            at = base;
        }
        match self.f.def_inst(at) {
            Some(Inst::SlotAddr(..)) => true,
            Some(Inst::ThreadPtr) => false,
            _ => !self.escapes,
        }
    }
    fn keeps(&self, op: &Inst) -> bool {
        match *op {
            Inst::Store(v, p, off, _) => self.leaves(p, off, self.f.ty(v).bytes()),
            Inst::AtomicStore(v, p, _) | Inst::AtomicRmw(_, p, v, _) | Inst::CmpXchg(p, v, ..) => self.leaves(p, 0, self.f.ty(v).bytes()),
            Inst::MemCopy(p, _, n, _) | Inst::MemMove(p, _, n, _) | Inst::MemSet(p, _, n, _) => match self.f.def_inst(n) {
                Some(Inst::Iconst(_, n)) if n as u64 <= 1 << 16 => self.leaves(p, 0, n as u32),
                _ => self.is_elsewhere(p),
            },
            Inst::Call(c, _) => !self.m.callee_sig(c).conv.is_own(),
            Inst::AtomicLoad(..) | Inst::Fence(_) | Inst::Syscall(_) => true,
            _ => !op.writes_mem(),
        }
    }
    fn goes_there_and_back(&self, q: &Question) -> bool {
        let mut is_lent = false;
        let changes_the_stack = |g: FuncId| self.m.decls[g].attrs.own_stack || self.m.decls[g].name == ON_OWN_STACK;
        for i in &self.f.blocks[q.away].insts {
            match self.f.insts[*i].op {
                Inst::Store(v, p, off, _) if off == WORDS[1] && self.is_thread(p) => match q.words.iter().position(|w| *w == v) {
                    Some(k) => is_lent = k == 0,
                    None => return false,
                },
                Inst::Call(Callee::Func(g), _) if changes_the_stack(g) => {}
                ref op if self.keeps(op) => {}
                _ => return false,
            }
        }
        !is_lent && matches!(self.f.blocks[q.away].term, Term::Jump(_))
    }
}

fn escapes(f: &Function, cfg: &Cfg) -> bool {
    let mut names: FxHashSet<Value> = FxHashSet::default();
    let mut out = false;
    for &b in &cfg.rpo {
        for i in &f.blocks[b].insts {
            let node = &f.insts[*i];
            let mut uses = 0;
            f.operands(&node.op, |v| uses += names.contains(&v) as u32);
            match node.op {
                Inst::ThreadPtr => _ = names.insert(node.first),
                Inst::Addr { base, .. } if names.contains(&base) => {
                    out |= uses > 1;
                    names.insert(node.first);
                }
                Inst::Load(_, p, ..) | Inst::Store(_, p, ..) | Inst::AtomicLoad(_, p, _) | Inst::AtomicStore(_, p, _) | Inst::AtomicRmw(_, p, ..) | Inst::CmpXchg(p, ..) if names.contains(&p) => out |= uses > 1,
                _ => out |= uses > 0,
            }
        }
        f.term_operands(&f.blocks[b].term, |v| out |= names.contains(&v));
    }
    out
}

fn asked(f: &Function) -> impl Iterator<Item = &BlockData> {
    f.blocks.iter().filter(|b| matches!(b.term, Term::Br { cond, .. } if matches!(f.def_inst(cond), Some(Inst::Cmp(Cc::Ne, x, _)) if matches!(f.def_inst(x), Some(Inst::Load(Type::I64, p, off, _)) if off == WORDS[0] && matches!(f.def_inst(p), Some(Inst::ThreadPtr))))))
}

pub fn asks(f: &Function) -> bool {
    asked(f).next().is_some()
}

fn run(body: &mut Body) -> Change {
    if asked(&body.f).nth(1).is_none() {
        return Change::None;
    }
    let cfg = body.cfg();
    let looks = Looks { m: body.cx.m, f: &body.f, escapes: escapes(&body.f, &cfg) };
    let questions = looks.questions(&cfg);
    let ways: FxHashMap<Block, &Question> = questions.values().filter(|q| looks.goes_there_and_back(q)).map(|q| (q.away, q)).collect();
    let mut ends: IndexVec<Block, Option<Block>> = IndexVec::from_elem(None, body.f.blocks.len());
    let mut again: Vec<(Block, Block)> = vec![];
    for &b in &cfg.rpo {
        let is_known = b != Function::ENTRY && cfg.preds[b].iter().all(|p| ends[*p].is_some() && ends[*p] == ends[cfg.preds[b][0]]);
        let before = if is_known { ends[cfg.preds[b][0]] } else { None };
        let data = &body.f.blocks[b];
        let stays = |insts: &[InstId]| insts.iter().all(|i| looks.keeps(&body.f.insts[*i].op));
        ends[b] = match questions.get(&b) {
            _ if ways.contains_key(&b) => before,
            Some(q) => match before.filter(|_| stays(&data.insts[..q.first])) {
                Some(asked) => {
                    again.push((b, asked));
                    Some(asked)
                }
                None => Some(b),
            },
            None => before.filter(|_| stays(&data.insts)),
        };
        if matches!(data.term, Term::Invoke { .. }) {
            ends[b] = None;
        }
    }
    if again.is_empty() {
        return Change::None;
    }
    let mut uses: FxHashMap<Value, Vec<InstId>> = again.iter().flat_map(|(b, _)| { let q = &questions[b]; [q.cond, q.words[0], q.words[1]] }).map(|v| (v, vec![])).collect();
    let mut kept: FxHashSet<Value> = FxHashSet::default();
    for &b in &cfg.rpo {
        for i in &body.f.blocks[b].insts {
            body.f.operands(&body.f.insts[*i].op, |v| if let Some(u) = uses.get_mut(&v) { u.push(*i) });
        }
        let own = questions.get(&b).map(|q| q.cond);
        body.f.term_operands(&body.f.blocks[b].term, |v| if own != Some(v) { _ = kept.insert(v) });
    }
    for (b, asked) in again {
        let q = &questions[&b];
        let Term::Br { cond, .. } = &mut body.f.blocks[b].term else { unreachable!("a question ends its block") };
        *cond = questions[&asked].cond;
        let Def::Inst(cmp, _) = body.f.values[q.cond].def else { unreachable!("a question is a comparison") };
        let is_only_asked = uses[&q.cond].is_empty() && !kept.contains(&q.cond);
        let away: FxHashSet<InstId> = body.f.blocks[q.away].insts.iter().copied().collect();
        let moves = q.words.iter().all(|w| !kept.contains(w) && uses[w].iter().all(|i| *i == cmp || away.contains(i)));
        if is_only_asked && moves {
            body.f.blocks[b].insts.retain(|i| *i != cmp && !q.loads.contains(i));
            body.f.blocks[q.away].insts.splice(0..0, q.loads);
        }
    }
    Change::Insts
}

const PRICE: f32 = 4.0;
const WORTH: f32 = 2.0;
const MOST_QUESTIONS: usize = 64;
const COPIED_ANYWAY: usize = 16;
const COPIED_FOR_EACH: usize = 30;
const COPIED_OF_MANY: usize = 100;
const TURNS: f32 = 8.0;
const SELDOM: f32 = 0.05;

struct Answered {
    at: Block,
    blocks: Vec<Block>,
    again: Vec<Block>,
    gain: f32,
}

struct Ahead<'a> {
    looks: Looks<'a>,
    cfg: &'a Cfg,
    loops: &'a Loops,
    questions: &'a FxHashMap<Block, Question>,
}

impl Ahead<'_> {
    fn stays(&self, insts: &[InstId]) -> bool {
        insts.iter().all(|i| self.looks.keeps(&self.looks.f.insts[*i].op))
    }
    fn before_loops(&self, mut at: Block) -> Block {
        loop {
            let l = self.loops.of[at];
            if l.is_none() {
                return at;
            }
            let of = &self.loops.loops[l];
            let ways: Vec<Block> = of.blocks.iter().filter_map(|b| self.questions.get(b)).map(|q| q.away).collect();
            let is_calm = |b: &Block| ways.contains(b) || self.stays(&self.looks.f.blocks[*b].insts) && !matches!(self.looks.f.blocks[*b].term, Term::Invoke { .. });
            if of.header == Function::ENTRY || !of.blocks.iter().all(is_calm) {
                return at;
            }
            at = self.cfg.idom[of.header];
        }
    }
    fn answered(&self, at: Block) -> Option<Answered> {
        let f = self.looks.f;
        if f.blocks[at].cold || matches!(f.blocks[at].term, Term::Invoke { .. }) {
            return None;
        }
        let blocks: Vec<Block> = self.cfg.rpo.iter().copied().filter(|b| *b != at && self.cfg.dominates(at, *b)).collect();
        let mut ends = vec![false; f.blocks.len()];
        let mut again: Vec<Block> = vec![];
        let mut changed = true;
        while changed {
            changed = false;
            again.clear();
            for &b in &blocks {
                let is_skipped = self.cfg.preds[b].iter().all(|p| (*p == at || again.contains(p)) && self.questions.get(p).is_some_and(|q| q.away == b));
                let before = self.cfg.preds[b].iter().any(|p| *p != at && ends[p.0 as usize]) && !is_skipped;
                let data = &f.blocks[b];
                if let Some(q) = self.questions.get(&b)
                    && !before
                    && self.stays(&data.insts[..q.first])
                {
                    again.push(b);
                }
                let after = !is_skipped && (before || !self.stays(&data.insts) || matches!(data.term, Term::Invoke { .. }));
                changed |= after && !std::mem::replace(&mut ends[b.0 as usize], after);
            }
        }
        let gain = self.gain(at, &blocks, &again);
        let ways = again.iter().map(|b| self.questions[b].away).collect::<Vec<_>>();
        let copied: usize = blocks.iter().filter(|b| !ways.contains(b)).map(|b| f.blocks[*b].insts.len()).sum();
        let whole: usize = f.blocks.iter().filter(|b| !b.cold).map(|b| b.insts.len()).sum();
        let is_small = copied <= COPIED_ANYWAY + COPIED_FOR_EACH * again.len() && (copied <= COPIED_OF_MANY || copied * 3 >= whole * 2);
        (gain >= WORTH && is_small).then_some(Answered { at, blocks, again, gain })
    }
    fn gain(&self, at: Block, blocks: &[Block], again: &[Block]) -> f32 {
        let f = self.looks.f;
        let mut often = vec![0f32; f.blocks.len()];
        often[at.0 as usize] = 1.0;
        let mut gain = if self.questions.contains_key(&at) { 0.0 } else { -PRICE };
        let only_ends = |b: Block| f.blocks[b].cold || f.blocks[b].insts.is_empty() && matches!(f.blocks[b].term, Term::Ret(_) | Term::Fail(_) | Term::Trap(_) | Term::Unreachable);
        for &b in blocks {
            let l = self.loops.of[b];
            let turns = if l.is_some() && self.loops.loops[l].header == b { TURNS } else { 1.0 };
            let share = match self.cfg.preds[b] {
                _ if f.blocks[b].cold => SELDOM,
                [p] => {
                    let mut others = false;
                    f.successors(p, |t| others |= t.block != b && !only_ends(t.block));
                    if others { 0.5 } else { 1.0 }
                }
                _ => 1.0,
            };
            let here = often[self.cfg.idom[b].0 as usize] * share * turns;
            often[b.0 as usize] = here;
            if again.contains(&b) {
                gain += PRICE * here;
            }
        }
        gain
    }
}

fn ask_first(body: &mut Body) -> Change {
    let counted = asked(&body.f).count();
    if counted == 0 || counted > MOST_QUESTIONS || body.cx.opts.small || counted == 1 && body.loops().loops.is_empty() {
        return Change::None;
    }
    let cfg = body.cfg();
    let loops = body.loops();
    let looks = Looks { m: body.cx.m, f: &body.f, escapes: escapes(&body.f, &cfg) };
    let questions = looks.questions(&cfg);
    let mut asked: Vec<Block> = questions.keys().copied().filter(|b| !body.f.blocks[*b].cold).collect();
    asked.sort_by_key(|b| cfg.rank(*b));
    let Some(&first) = asked.first() else { return Change::None };
    let ahead = Ahead { looks, cfg: &cfg, loops: &loops, questions: &questions };
    let mut places: Vec<Block> = asked.clone();
    places.extend(asked.windows(2).map(|w| cfg.common_dominator(w[0], w[1])));
    places.push(asked.iter().fold(first, |a, b| cfg.common_dominator(a, *b)));
    places.extend(places.clone().into_iter().map(|b| ahead.before_loops(b)));
    places.sort_by_key(|b| cfg.rank(*b));
    places.dedup();
    let Some(best) = places.into_iter().filter_map(|b| ahead.answered(b)).reduce(|a, b| if b.gain > a.gain { b } else { a }) else { return Change::None };
    let own = questions.get(&best.at).map(|q| q.cond);
    let heres: Vec<(Block, Target)> = best.again.iter().map(|b| match body.f.blocks[*b].term {
        Term::Br { els, .. } => (*b, els),
        _ => unreachable!("a question ends its block"),
    }).collect();
    let f = &mut body.f;
    let mut copy = Cloner::default();
    copy.region(f, &best.blocks);
    for b in &best.blocks {
        let copied = copy.block(*b);
        f.blocks[copied].cold = true;
    }
    let (at, term) = (best.at, f.blocks[best.at].term);
    match own {
        Some(_) => {
            let Term::Br { then, .. } = &mut f.blocks[at].term else { unreachable!("a question ends its block") };
            then.block = copy.block(then.block);
        }
        None => {
            let span = f.blocks[at].term_span;
            let asks = |f: &mut Function, op: Inst, ty: Type| {
                let i = f.make_inst(op, &[ty], span);
                f.blocks[at].insts.push(i);
                f.insts[i].first
            };
            let pointer = f.pointer();
            let word = Mem::natural(Type::I64);
            let thread = asks(f, Inst::ThreadPtr, pointer);
            let [current, owner] = WORDS.map(|w| asks(f, Inst::Load(Type::I64, thread, w, word), Type::I64));
            let cond = asks(f, Inst::Cmp(Cc::Ne, current, owner), Type::B1);
            let (here, away) = (f.add_block(), f.add_block());
            let copied = copy.term(f, term);
            (f.blocks[here].term, f.blocks[here].term_span) = (term, span);
            (f.blocks[away].term, f.blocks[away].term_span, f.blocks[away].cold) = (copied, span, true);
            let to = |block| Target { block, args: List::default() };
            f.blocks[at].term = Term::Br { cond, then: to(away), els: to(here), hint: Hint::Unlikely };
        }
    }
    for (b, here) in heres {
        f.blocks[b].term = Term::Jump(here);
    }
    Change::Cfg
}

fn name_thread_again(body: &mut Body) -> Change {
    let f = &body.f;
    let named: Vec<(Block, Value)> = f.blocks.iter_enumerated().filter(|(_, b)| !b.cold).flat_map(|(at, b)| b.insts.iter().filter(|i| matches!(f.insts[**i].op, Inst::ThreadPtr)).map(move |i| (at, f.insts[*i].first))).collect();
    if named.is_empty() || !f.blocks.iter().any(|b| b.cold) {
        return Change::None;
    }
    let cfg = body.cfg();
    let mut anew: Vec<(Value, Vec<(Block, Vec<Block>)>)> = vec![];
    for (at, thread) in named {
        let mut tops: Vec<(Block, Vec<Block>)> = vec![];
        let mut is_kept = false;
        for &b in cfg.rpo.iter().filter(|b| **b != at) {
            let mut is_used = false;
            body.f.blocks[b].insts.iter().for_each(|i| body.f.operands(&body.f.insts[*i].op, |v| is_used |= v == thread));
            body.f.term_operands(&body.f.blocks[b].term, |v| is_used |= v == thread);
            if is_used {
                is_kept |= !body.f.blocks[b].cold;
                let mut top = b;
                while body.f.blocks[cfg.idom[top]].cold {
                    top = cfg.idom[top];
                }
                match tops.iter_mut().find(|t| t.0 == top) {
                    Some((_, blocks)) => blocks.push(b),
                    None => tops.push((top, vec![b])),
                }
            }
        }
        if !is_kept && !tops.is_empty() {
            anew.push((thread, tops));
        }
    }
    if anew.is_empty() {
        return Change::None;
    }
    let pointer = body.f.pointer();
    for (thread, tops) in anew {
        for (top, blocks) in tops {
            let i = body.f.make_inst(Inst::ThreadPtr, &[pointer], body.f.blocks[top].term_span);
            body.f.blocks[top].insts.insert(0, i);
            let again = body.f.insts[i].first;
            crate::edit::rename(&mut body.f, &blocks, &[(thread, again)].into_iter().collect());
        }
    }
    Change::Insts
}
