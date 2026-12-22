use dream_base::{FxHashMap, List, Span};
use dream_ir::cfg::{Cfg, Edges};
use dream_ir::*;

pub type Subst = FxHashMap<Value, Value>;

pub fn get(m: &Subst, v: Value) -> Value {
    m.get(&v).copied().unwrap_or(v)
}

pub fn for_targets(f: &mut Function, b: Block, mut g: impl FnMut(&mut Target, &mut dream_base::Pool<Value>)) {
    let Function { blocks, vals, cases, .. } = f;
    match &mut blocks[b].term {
        Term::Jump(t) => g(t, vals),
        Term::Br { then, els, .. } => {
            g(then, vals);
            g(els, vals);
        }
        Term::Switch { cases: c, default, .. } => {
            for (_, t) in &mut cases[*c] {
                g(t, vals);
            }
            g(default, vals);
        }
        Term::Invoke { ok, err, .. } => {
            g(ok, vals);
            g(err, vals);
        }
        _ => {}
    }
}

pub fn retarget(f: &mut Function, b: Block, old: Block, new: Block) {
    for_targets(f, b, |t, _| {
        if t.block == old {
            t.block = new;
        }
    });
}

pub fn push_args(f: &mut Function, from: Block, to: Block, extra: &[Value]) {
    if extra.is_empty() {
        return;
    }
    for_targets(f, from, |t, vals| {
        if t.block == to {
            let start = vals.raw.len() as u32;
            for k in t.args.range() {
                let v = vals.raw[k];
                vals.raw.push(v);
            }
            vals.raw.extend_from_slice(extra);
            t.args = List::new(start, t.args.len + extra.len() as u32);
        }
    });
}

pub fn invoke_results(f: &Function, m: &Module, b: Block, to: Block) -> usize {
    match f.blocks[b].term {
        Term::Invoke { callee, ok, err, .. } => {
            let s = m.callee_sig(callee);
            if ok.block == to {
                s.rets.len()
            } else if err.block == to {
                s.errs.as_ref().map_or(0, |e| e.len())
            } else {
                0
            }
        }
        _ => 0,
    }
}

pub fn replace_uses(f: &mut Function, blocks: impl IntoIterator<Item = Block>, m: &Subst) {
    if m.is_empty() {
        return;
    }
    for b in blocks {
        for k in 0..f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[k];
            f.map_operands(i, |v| get(m, v));
        }
        f.map_term_operands(b, |v| get(m, v));
    }
}

pub fn remove_params(f: &mut Function, b: Block, preds: &[Block], dead: &[bool]) {
    let mut n = 0u32;
    let ps = std::mem::take(&mut f.blocks[b].params);
    let mut keep = vec![];
    for (k, p) in ps.into_iter().enumerate() {
        if !dead[k] {
            f.values[p].def = Def::Param(b, n);
            keep.push(p);
            n += 1;
        }
    }
    f.blocks[b].params = keep;
    let mut done: Vec<Block> = vec![];
    for &p in preds {
        if done.contains(&p) {
            continue;
        }
        done.push(p);
        for_targets(f, p, |t, vals| {
            if t.block == b {
                let start = vals.raw.len() as u32;
                for (k, r) in t.args.range().enumerate() {
                    if !dead[k] {
                        let v = vals.raw[r];
                        vals.raw.push(v);
                    }
                }
                t.args = List::new(start, vals.raw.len() as u32 - start);
            }
        });
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Node {
    Val(Value),
    Phi(u32),
}
struct Phi {
    block: Block,
    args: Vec<Node>,
}
pub struct SsaFix<'a> {
    preds: &'a Edges,
    ty: Type,
    at_end: FxHashMap<Block, Node>,
    at_start: FxHashMap<Block, Node>,
    phis: Vec<Phi>,
    todo: Vec<u32>,
    wants: Vec<(Site, Block, bool)>,
    reads: Vec<(Site, Node)>,
}
#[derive(Clone, Copy, Debug)]
pub enum Site {
    Inst(InstId),
    Term(Block),
    Extra(u32),
}
impl<'a> SsaFix<'a> {
    pub fn new(preds: &'a Edges, ty: Type) -> Self {
        SsaFix { preds, ty, at_end: FxHashMap::default(), at_start: FxHashMap::default(), phis: vec![], todo: vec![], wants: vec![], reads: vec![] }
    }
    pub fn define(&mut self, b: Block, v: Value) {
        self.at_end.insert(b, Node::Val(v));
    }
    pub fn define_start(&mut self, b: Block, v: Value) {
        self.at_start.insert(b, Node::Val(v));
    }
    fn start(&mut self, b: Block) -> Node {
        if let Some(&n) = self.at_start.get(&b) {
            return n;
        }
        let mut chain = vec![b];
        let mut x = b;
        let node = loop {
            if self.preds[x].len() != 1 {
                break None;
            }
            let p = self.preds[x][0];
            if let Some(&n) = self.at_end.get(&p) {
                break Some(n);
            }
            if let Some(&n) = self.at_start.get(&p) {
                break Some(n);
            }
            chain.push(p);
            x = p;
        };
        if let Some(n) = node {
            for c in chain {
                self.at_start.insert(c, n);
            }
            return n;
        }
        assert!(!self.preds[x].is_empty(), "use of a value not defined on every path");
        let id = self.phis.len() as u32;
        self.phis.push(Phi { block: x, args: vec![] });
        for c in chain {
            self.at_start.insert(c, Node::Phi(id));
        }
        self.todo.push(id);
        Node::Phi(id)
    }
    fn end(&mut self, b: Block) -> Node {
        match self.at_end.get(&b) {
            Some(&n) => n,
            None => self.start(b),
        }
    }
    fn drain(&mut self) {
        while let Some(id) = self.todo.pop() {
            let x = self.phis[id as usize].block;
            for k in 0..self.preds[x].len() {
                let a = self.end(self.preds[x][k]);
                self.phis[id as usize].args.push(a);
            }
        }
    }
    pub fn read_start(&mut self, b: Block, s: Site) {
        self.wants.push((s, b, false));
    }
    pub fn read_end(&mut self, b: Block, s: Site) {
        self.wants.push((s, b, true));
    }
    pub fn finish(self, f: &mut Function) -> Vec<(Site, Value)> {
        self.finish_tracked(f).0
    }
    pub fn finish_tracked(mut self, f: &mut Function) -> (Vec<(Site, Value)>, Vec<(Block, Value)>) {
        for (s, b, end) in std::mem::take(&mut self.wants) {
            let n = if end { self.end(b) } else { self.start(b) };
            self.drain();
            self.reads.push((s, n));
        }
        let n = self.phis.len();
        let mut to: Vec<Node> = (0..n as u32).map(Node::Phi).collect();
        fn find(to: &mut [Node], mut x: Node) -> Node {
            while let Node::Phi(i) = x {
                let t = to[i as usize];
                if t == x {
                    break;
                }
                x = t;
            }
            x
        }
        let mut changed = n > 0;
        while changed {
            changed = false;
            for i in 0..n {
                if to[i] != Node::Phi(i as u32) {
                    continue;
                }
                let mut only = None;
                let mut many = false;
                for k in 0..self.phis[i].args.len() {
                    let a = find(&mut to, self.phis[i].args[k]);
                    if a == Node::Phi(i as u32) || only == Some(a) {
                        continue;
                    }
                    many |= only.is_some();
                    only = Some(a);
                }
                if !many && let Some(o) = only {
                    to[i] = o;
                    changed = true;
                }
            }
        }
        let mut live = vec![false; n];
        let mut work = vec![];
        for k in 0..self.reads.len() {
            let r = find(&mut to, self.reads[k].1);
            self.reads[k].1 = r;
            work.push(r);
        }
        while let Some(x) = work.pop() {
            if let Node::Phi(i) = x
                && !std::mem::replace(&mut live[i as usize], true)
            {
                for k in 0..self.phis[i as usize].args.len() {
                    let a = find(&mut to, self.phis[i as usize].args[k]);
                    self.phis[i as usize].args[k] = a;
                    work.push(a);
                }
            }
        }
        let vals: Vec<Value> = (0..n).map(|i| if live[i] { f.add_param(self.phis[i].block, self.ty) } else { Value::NONE }).collect();
        let val = |x: Node| match x {
            Node::Val(v) => v,
            Node::Phi(i) => vals[i as usize],
        };
        let mut pushed = vec![];
        for i in 0..n {
            if live[i] {
                let b = self.phis[i].block;
                for k in 0..self.phis[i].args.len() {
                    let p = self.preds[b][k];
                    if self.preds[b][..k].contains(&p) {
                        continue;
                    }
                    let v = val(self.phis[i].args[k]);
                    push_args(f, p, b, &[v]);
                    pushed.push((p, v));
                }
            }
        }
        (self.reads.iter().map(|&(s, x)| (s, val(x))).collect(), pushed)
    }
}

pub fn set_operand(f: &mut Function, s: Site, old: Value, new: Value) {
    let swap = |o: Value| if o == old { new } else { o };
    match s {
        Site::Inst(i) => f.map_operands(i, swap),
        Site::Term(b) => f.map_term_operands(b, swap),
        Site::Extra(_) => {}
    }
}

pub fn eval_cmp(cc: Cc, a: i64, b: i64) -> bool {
    let (ua, ub) = (a as u64, b as u64);
    match cc {
        Cc::Eq => a == b,
        Cc::Ne => a != b,
        Cc::Slt => a < b,
        Cc::Sle => a <= b,
        Cc::Sgt => a > b,
        Cc::Sge => a >= b,
        Cc::Ult => ua < ub,
        Cc::Ule => ua <= ub,
        Cc::Ugt => ua > ub,
        Cc::Uge => ua >= ub,
    }
}

fn known_cmp(f: &Function, cc: Cc, a: Value, b: Value) -> Option<bool> {
    let ty = f.ty(a);
    if ty.is_vector() {
        return None;
    }
    let of = |v: Value| f.as_iconst(v).map(|c| if ty == Type::B1 { -(c & 1) } else { c });
    Some(eval_cmp(cc, of(a)?, of(b)?))
}

pub fn const_cond(f: &Function, v: Value) -> Option<bool> {
    match f.def_inst(v)? {
        Inst::Iconst(_, c) => Some(c & 1 != 0),
        Inst::Cmp(cc, a, b) => known_cmp(f, cc, a, b),
        _ => None,
    }
}

pub fn merge_chains(f: &mut Function, keep: impl Fn(Block) -> bool) -> bool {
    let cfg = Cfg::compute(f);
    let mut map = Subst::default();
    let mut gone = dream_base::BitSet::new(f.blocks.len());
    for &b in &cfg.rpo {
        if gone.contains(b.0 as usize) {
            continue;
        }
        while let Term::Jump(t) = f.blocks[b].term {
            let s = t.block;
            if s == b || cfg.preds[s].len() != 1 || keep(s) || f.blocks[s].cold != f.blocks[b].cold {
                break;
            }
            for k in 0..t.args.len() {
                let p = f.blocks[s].params[k];
                let a = f.vals[t.args][k];
                map.insert(p, a);
            }
            let sb = std::mem::take(&mut f.blocks[s]);
            f.blocks[b].insts.extend(sb.insts);
            f.blocks[b].term = sb.term;
            f.blocks[b].term_span = sb.term_span;
            f.blocks[s].term = Term::Unreachable;
            gone.insert(s.0 as usize);
        }
    }
    if gone.count() == 0 {
        return false;
    }
    resolve_map(&mut map);
    replace_uses(f, cfg.rpo.iter().copied().filter(|b| !gone.contains(b.0 as usize)), &map);
    true
}

pub fn resolve_map(map: &mut Subst) {
    let keys: Vec<Value> = map.keys().copied().collect();
    for k in keys {
        let mut v = map[&k];
        while let Some(&n) = map.get(&v) {
            v = n;
        }
        map.insert(k, v);
    }
}

pub fn insert_before(f: &mut Function, b: Block, at: usize, op: Inst, span: Span) -> Value {
    let tys = f.result_types(&op).expect("not a call");
    let i = f.make_inst(op, tys.as_slice(), span);
    f.blocks[b].insts.insert(at, i);
    f.insts[i].first
}

pub fn append(f: &mut Function, b: Block, op: Inst, span: Span) -> Value {
    let at = f.blocks[b].insts.len();
    insert_before(f, b, at, op, span)
}

pub struct Emit<'a> {
    pub f: &'a mut Function,
    pub out: Vec<InstId>,
    pub span: Span,
}
impl<'a> Emit<'a> {
    pub fn new(f: &'a mut Function, span: Span) -> Self {
        Emit { f, out: vec![], span }
    }
    pub fn ins(&mut self, op: Inst) -> Value {
        let tys = self.f.result_types(&op).expect("not a call");
        let i = self.f.make_inst(op, tys.as_slice(), self.span);
        self.out.push(i);
        self.f.insts[i].first
    }
    pub fn iconst(&mut self, ty: Type, v: i64) -> Value {
        self.ins(Inst::Iconst(ty, wrap(ty, v)))
    }
    pub fn vconst(&mut self, ty: Type, bytes: Vec<u8>) -> Value {
        let c = self.f.consts.push(bytes.into());
        self.ins(Inst::Vconst(ty, c))
    }
    pub fn shuffle(&mut self, a: Value, b: Value, mask: Vec<u8>) -> Value {
        let c = self.f.consts.push(mask.into());
        self.ins(Inst::Shuffle(a, b, c))
    }
    pub fn bin(&mut self, op: BinOp, a: Value, b: Value) -> Value {
        let ty = self.f.ty(a);
        if let (Some(x), Some(y)) = (self.f.as_iconst(a), self.f.as_iconst(b)) {
            let r = match op {
                BinOp::Add => Some(x.wrapping_add(y)),
                BinOp::Sub => Some(x.wrapping_sub(y)),
                BinOp::Mul => Some(x.wrapping_mul(y)),
                BinOp::And => Some(x & y),
                BinOp::Or => Some(x | y),
                BinOp::UMin if ty == Type::I64 => Some((x as u64).min(y as u64) as i64),
                BinOp::UMax if ty == Type::I64 => Some((x as u64).max(y as u64) as i64),
                BinOp::LShr if ty == Type::I64 => Some((x as u64 >> (y & 63)) as i64),
                _ => None,
            };
            if let Some(r) = r {
                return self.iconst(ty, r);
            }
        }
        match (op, self.f.as_iconst(b)) {
            (BinOp::Add | BinOp::Sub | BinOp::LShr | BinOp::Shl | BinOp::AShr, Some(0)) | (BinOp::Mul, Some(1)) if !ty.is_vector() => return a,
            _ => {}
        }
        if op == BinOp::Add && !ty.is_vector() && self.f.as_iconst(a) == Some(0) {
            return b;
        }
        self.ins(Inst::Bin(op, a, b))
    }
    pub fn bini(&mut self, op: BinOp, a: Value, b: i64) -> Value {
        let ty = self.f.ty(a);
        let b = self.iconst(ty, b);
        self.bin(op, a, b)
    }
    pub fn cmp(&mut self, cc: Cc, a: Value, b: Value) -> Value {
        match known_cmp(self.f, cc, a, b) {
            Some(r) => self.iconst(Type::B1, r as i64),
            None => self.ins(Inst::Cmp(cc, a, b)),
        }
    }
    pub fn and(&mut self, a: Value, b: Value) -> Value {
        match (self.f.as_iconst(a), self.f.as_iconst(b)) {
            (Some(x), _) if self.f.ty(a) == Type::B1 => return if x & 1 != 0 { b } else { a },
            (_, Some(x)) if self.f.ty(a) == Type::B1 => return if x & 1 != 0 { a } else { b },
            _ => {}
        }
        self.ins(Inst::Bin(BinOp::And, a, b))
    }
    pub fn select(&mut self, c: Value, a: Value, b: Value) -> Value {
        match self.f.as_iconst(c) {
            Some(x) if self.f.ty(c) == Type::B1 => {
                if x & 1 != 0 {
                    a
                } else {
                    b
                }
            }
            _ => self.ins(Inst::Select(c, a, b)),
        }
    }
    pub fn cast(&mut self, op: CastOp, ty: Type, a: Value) -> Value {
        if self.f.ty(a) == ty {
            return a;
        }
        self.ins(Inst::Cast(op, ty, a))
    }
    pub fn list(&mut self, v: &[Value]) -> List<Value> {
        self.f.vals.extend(v.iter().copied())
    }
    pub fn target(&mut self, block: Block, v: &[Value]) -> Target {
        Target { block, args: self.list(v) }
    }
    pub fn append_to(self, b: Block) {
        self.f.blocks[b].insts.extend(self.out);
    }
}

pub fn wrap(ty: Type, v: i64) -> i64 {
    match ty.scalar_bits() {
        1 => v & 1,
        64 => v,
        b => v << (64 - b) >> (64 - b),
    }
}

pub fn assume_resumed(f: &mut Function, b: Block, fact: Option<(usize, Cc, Value)>, span: Span) {
    if let Some((k, cc, n)) = fact {
        let p = f.blocks[b].params[k];
        let c = append(f, b, Inst::Cmp(cc, p, n), span);
        let i = f.make_inst(Inst::Assume(c), &[], span);
        f.blocks[b].insts.push(i);
    }
}
