use crate::legalize::half;
use crate::*;
use dream_base::FxHashMap;

fn in_halves(tys: &[Type], most: u32) -> Vec<Type> {
    tys.iter().flat_map(|t| std::iter::repeat_n(if t.bytes() > most { half(*t) } else { *t }, 1 + (t.bytes() > most) as usize)).collect()
}

impl Sig {
    pub fn is_wide(&self, most: u32) -> bool {
        self.params.iter().map(|p| p.ty).chain(self.rets.iter().copied()).chain(self.errs.iter().flatten().copied()).any(|t| t.bytes() > most)
    }
    pub fn passed_in_halves(&self, most: u32) -> Sig {
        if !self.is_wide(most) {
            return self.clone();
        }
        let params = self.params.iter().flat_map(|p| if p.ty.bytes() > most { vec![Param { ty: half(p.ty), ..*p }; 2] } else { vec![*p] }).collect();
        Sig { params, rets: in_halves(&self.rets, most), errs: self.errs.as_ref().map(|e| in_halves(e, most)), conv: self.conv }
    }
}

struct Passer {
    f: Function,
    most: u32,
    renamed: FxHashMap<Value, Value>,
}

impl Passer {
    fn wide(&self, v: Value) -> bool {
        self.f.ty(v).bytes() > self.most
    }
    fn any_wide(&self, l: List<Value>) -> bool {
        self.f.vals[l].iter().any(|v| self.wide(*v))
    }
    fn split(&mut self, l: List<Value>, span: Span, into: &mut Vec<InstId>) -> List<Value> {
        if !self.any_wide(l) {
            return l;
        }
        let mut new = vec![];
        for v in self.f.vals[l].to_vec() {
            if !self.wide(v) {
                new.push(v);
                continue;
            }
            let ty = self.f.ty(v);
            let n = ty.lanes() as u8 / 2;
            for from in [0, n] {
                let c = self.f.consts.push((from..from + n).collect());
                let i = self.f.make_inst(Inst::Shuffle(v, v, c), &[half(ty)], span);
                into.push(i);
                new.push(self.f.insts[i].first);
            }
        }
        self.f.vals.extend(new)
    }
    fn join(&mut self, old: Value, [low, high]: [Value; 2], span: Span) -> InstId {
        let c = self.f.consts.push((0..self.f.ty(old).lanes() as u8).collect());
        let i = self.f.insts.push(InstNode { op: Inst::Shuffle(low, high, c), first: old, count: 1 });
        self.f.spans.push(span);
        self.f.values[old].def = Def::Inst(i, 0);
        i
    }
    fn joined(&mut self, old: &[Value], mut new: impl Iterator<Item = Value>, span: Span, into: &mut Vec<InstId>) {
        for &v in old {
            let first = new.next().unwrap();
            if self.wide(v) {
                let second = new.next().unwrap();
                into.push(self.join(v, [first, second], span));
            } else {
                self.renamed.insert(v, first);
            }
        }
    }
    fn call(&mut self, i: InstId, into: &mut Vec<InstId>) {
        let span = self.f.spans[i];
        let node = self.f.insts[i];
        let Inst::Call(callee, args) = node.op else { return into.push(i) };
        let args = self.split(args, span, into);
        self.f.insts[i].op = Inst::Call(callee, args);
        let old: Vec<Value> = node.results().collect();
        if !old.iter().any(|v| self.wide(*v)) {
            return into.push(i);
        }
        let tys = in_halves(&old.iter().map(|v| self.f.ty(*v)).collect::<Vec<_>>(), self.most);
        let new = self.f.make_inst(Inst::Call(callee, args), &tys, span);
        self.f.insts[i].op = Inst::Nop;
        into.push(new);
        let results = self.f.insts[new].results();
        self.joined(&old, results, span, into);
    }
    fn landing(&mut self, t: Target, span: Span) -> Target {
        let params = self.f.blocks[t.block].params.clone();
        let own = params.len() - self.f.vals[t.args].len();
        if !params[..own].iter().any(|v| self.wide(*v)) {
            return t;
        }
        let b = self.f.add_block();
        self.f.blocks[b].cold = self.f.blocks[t.block].cold;
        let (mut passed, mut insts) = (vec![], vec![]);
        for p in &params[..own] {
            let ty = self.f.ty(*p);
            if self.wide(*p) {
                let halves = [0, 1].map(|_| self.f.add_param(b, half(ty)));
                let whole = self.f.values.push(ValueData { ty, def: Def::Param(b, 0) });
                insts.push(self.join(whole, halves, span));
                passed.push(whole);
            } else {
                passed.push(self.f.add_param(b, ty));
            }
        }
        passed.extend(self.f.vals[t.args].to_vec());
        let args = self.f.vals.extend(passed);
        self.f.blocks[b].insts = insts;
        self.f.blocks[b].term = Term::Jump(Target { block: t.block, args });
        self.f.blocks[b].term_span = span;
        Target { block: b, args: List::default() }
    }
    fn block(&mut self, b: Block) {
        let mut insts = vec![];
        if b == Function::ENTRY {
            let old = std::mem::take(&mut self.f.blocks[b].params);
            let tys = in_halves(&old.iter().map(|v| self.f.ty(*v)).collect::<Vec<_>>(), self.most);
            let new: Vec<Value> = tys.iter().map(|t| self.f.add_param(b, *t)).collect();
            self.joined(&old, new.into_iter(), Span::NONE, &mut insts);
        }
        for i in std::mem::take(&mut self.f.blocks[b].insts) {
            self.call(i, &mut insts);
        }
        let span = self.f.blocks[b].term_span;
        let mut term = self.f.blocks[b].term;
        if let Term::Ret(l) | Term::Fail(l) | Term::TailCall(_, l) | Term::Invoke { args: l, .. } = &mut term {
            *l = self.split(*l, span, &mut insts);
        }
        if let Term::Invoke { ok, err, .. } = &mut term {
            *ok = self.landing(*ok, span);
            *err = self.landing(*err, span);
        }
        self.f.blocks[b].insts = insts;
        self.f.blocks[b].term = term;
    }
}

impl Function {
    pub fn passes_wide(&self, most: u32) -> bool {
        self.sig.is_wide(most)
            || self.values.iter().any(|v| v.ty.bytes() > most)
                && (self.insts.iter().any(|n| matches!(n.op, Inst::Call(_, l) if self.vals[l].iter().copied().chain(n.results()).any(|v| self.ty(v).bytes() > most)))
                    || self.blocks.iter().any(|b| matches!(b.term, Term::TailCall(..) | Term::Invoke { .. })))
    }
    pub fn passed_in_halves(self, most: u32) -> Function {
        let mut p = Passer { f: self, most, renamed: FxHashMap::default() };
        for b in 0..p.f.blocks.len() as u32 {
            p.block(Block(b));
        }
        p.f.sig = p.f.sig.passed_in_halves(most);
        let Passer { mut f, renamed, .. } = p;
        if !renamed.is_empty() {
            let new = |v: Value| renamed.get(&v).copied().unwrap_or(v);
            f.insts.ids().for_each(|i| f.map_operands(i, new));
            f.blocks.ids().for_each(|b| f.map_term_operands(b, new));
        }
        f
    }
}
