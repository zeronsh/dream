use crate::dice::Dice;
use dream_base::{Diag, List, Span, Symbol};
use dream_prove::visit::children;
use dream_thir::*;

const ROUNDS: usize = 60;
const MOST_LEAVES: usize = 400;
const DEEPEST: usize = 2;

#[derive(Clone, Copy, PartialEq)]
pub enum Root {
    Local(LocalId),
    Before(LocalId),
    Kept(usize),
}
#[derive(Clone, Copy, PartialEq)]
pub enum Leaf {
    Value,
    Length,
    Is(u32),
}
#[derive(Clone)]
pub struct Seen {
    root: Root,
    whole: Ty,
    steps: Vec<(u32, Ty)>,
    pub leaf: Leaf,
    ty: Ty,
}
#[derive(Clone)]
pub enum Side {
    Of(Seen),
    Number(i128),
    Next(Seen),
    Item(Seen, Box<Side>),
}
#[derive(Clone)]
pub enum Said {
    Compared(BinOp, Side, Side, Ty),
    Holds(Seen),
    Either(Box<Said>, Box<Said>),
}
#[derive(Clone)]
enum What {
    Asked(Said),
    Kept(Seen),
}
struct Item {
    block: ExprId,
    at: usize,
    what: What,
    span: Span,
    gone: bool,
}
struct Plan {
    def: DefId,
    before: Box<Body>,
    items: Vec<Item>,
}

pub struct Walk<'a> {
    p: &'a Program,
    b: &'a Body,
    d: &'a mut Dice,
    items: Vec<Item>,
    pub loops: Vec<(ExprId, Vec<Seen>)>,
    numbers: Vec<i128>,
    often: usize,
}

fn bounds(t: IntTy) -> (i128, i128) {
    let bits = t.bits();
    if t.signed() { (-(1 << (bits - 1)), (1 << (bits - 1)) - 1) } else { (0, (1 << bits) - 1) }
}

impl<'a> Walk<'a> {
    pub fn over(p: &'a Program, b: &'a Body, d: &'a mut Dice, often: usize) -> Walk<'a> {
        let numbers = b.exprs.raw.iter().filter_map(|e| if let ExprKind::Int(n) = e.kind { Some(n) } else { None }).collect();
        Walk { p, b, d, items: vec![], loops: vec![], numbers, often }
    }
    pub fn leaves(&self, root: Root, whole: Ty) -> Vec<Seen> {
        let mut out = vec![];
        self.leaves_of(root, whole, whole, &mut vec![], &mut out);
        out
    }
    fn leaves_of(&self, root: Root, whole: Ty, t: Ty, steps: &mut Vec<(u32, Ty)>, out: &mut Vec<Seen>) {
        let mut leaf = |leaf, ty| out.push(Seen { root, whole, steps: steps.clone(), leaf, ty });
        match t.kind() {
            TyKind::Int(_) | TyKind::Bool | TyKind::Char => leaf(Leaf::Value, t),
            TyKind::Str | TyKind::Slice(_) => leaf(Leaf::Length, t),
            TyKind::Adt(d, _) if [dream_base::sym::VEC, dream_base::sym::STRING].iter().any(|s| self.p.lang.items.get(s) == Some(&d)) => leaf(Leaf::Length, t),
            TyKind::Tuple(ts) if steps.len() < DEEPEST => {
                for (i, x) in ts.iter().enumerate() {
                    steps.push((i as u32, *x));
                    self.leaves_of(root, whole, *x, steps, out);
                    steps.pop();
                }
            }
            TyKind::Adt(d, _) if self.p.adts.get(&d).is_some_and(|a| a.is_enum) => {
                for v in 0..self.p.adts[&d].variants.len().min(4) {
                    out.push(Seen { root, whole, steps: steps.clone(), leaf: Leaf::Is(v as u32), ty: t });
                }
            }
            TyKind::Adt(d, args) if steps.len() < DEEPEST && !self.p.is_std(d) && self.p.adts.contains_key(&d) => {
                for (i, f) in self.p.adts[&d].variants[0].fields.iter().enumerate() {
                    let ft = f.ty.subst(args);
                    steps.push((i as u32, ft));
                    self.leaves_of(root, whole, ft, steps, out);
                    steps.pop();
                }
            }
            _ => {}
        }
    }
    fn bind(&self, pat: PatId, scope: &mut Vec<Seen>) {
        pat_nodes(self.b, pat, &mut |q| {
            if let PatKind::Bind { local, .. } = self.b.pats[q].kind {
                self.enter(local, scope);
            }
        });
    }
    pub fn enter(&self, l: LocalId, scope: &mut Vec<Seen>) {
        if scope.len() < MOST_LEAVES {
            scope.extend(self.leaves(Root::Local(l), self.b.locals[l].ty));
        }
    }
    fn found_true(&self, cond: ExprId, scope: &mut Vec<Seen>) {
        match self.b.exprs[cond].kind {
            ExprKind::Is(_, _, p) => self.bind(p, scope),
            ExprKind::Logic(LogicOp::And, x, y) => {
                self.found_true(x, scope);
                self.found_true(y, scope);
            }
            _ => {}
        }
    }
    pub fn walk(&mut self, e: ExprId, scope: &[Seen]) {
        if e.is_none() {
            return;
        }
        let b = self.b;
        match b.exprs[e].kind {
            ExprKind::Comptime(_) | ExprKind::Quant { .. } | ExprKind::Old(_) | ExprKind::Coerce(Coercion::ToGhost, _) => {}
            ExprKind::Block { stmts, tail } => {
                let mut inside = scope.to_vec();
                for (at, s) in b.stmts[stmts].iter().enumerate() {
                    self.ask(e, at, &mut inside);
                    match s.kind {
                        StmtKind::Let { pat, init, els, .. } => {
                            self.walk(init, &inside);
                            self.walk(els, &inside);
                            self.bind(pat, &mut inside);
                        }
                        StmtKind::Expr(x) | StmtKind::Expect(x) | StmtKind::Provide { value: x, .. } | StmtKind::Defer(x) => self.walk(x, &inside),
                        StmtKind::Assert { .. } | StmtKind::Assume(_) | StmtKind::Ghost(_) => {}
                    }
                }
                self.ask(e, stmts.len(), &mut inside);
                self.walk(tail, &inside);
            }
            ExprKind::If { cond, then, els } => {
                self.walk(cond, scope);
                let mut inside = scope.to_vec();
                self.found_true(cond, &mut inside);
                self.walk(then, &inside);
                self.walk(els, scope);
            }
            ExprKind::While { cond, body, .. } => {
                self.loops.push((e, scope.to_vec()));
                self.walk(cond, scope);
                let mut inside = scope.to_vec();
                self.found_true(cond, &mut inside);
                self.walk(body, &inside);
            }
            ExprKind::Loop { body, .. } => {
                self.loops.push((e, scope.to_vec()));
                self.walk(body, scope);
            }
            ExprKind::For { pat, iter, body, .. } => {
                self.walk(iter, scope);
                let mut inside = scope.to_vec();
                self.bind(pat, &mut inside);
                self.loops.push((e, inside.clone()));
                self.walk(body, &inside);
            }
            ExprKind::Match { scrut: value, arms, .. } | ExprKind::Catch { value, arms } | ExprKind::CatchResult { value, arms } => {
                self.walk(value, scope);
                for a in &b.arms[arms] {
                    let mut inside = scope.to_vec();
                    self.bind(a.pat, &mut inside);
                    self.walk(a.guard, &inside);
                    self.walk(a.body, &inside);
                }
            }
            ExprKind::Closure(c) => {
                let c = &b.closures[c];
                let mut inside = vec![];
                c.captures.iter().for_each(|x| self.enter(x.local, &mut inside));
                for p in &c.params {
                    self.enter(p.local, &mut inside);
                    self.bind(p.pat, &mut inside);
                }
                self.walk(c.body, &inside);
            }
            _ => {
                let mut kids = vec![];
                children(b, e, &mut |c| kids.push(c));
                kids.into_iter().for_each(|k| self.walk(k, scope));
            }
        }
    }
    fn ask(&mut self, block: ExprId, at: usize, scope: &mut Vec<Seen>) {
        if scope.is_empty() {
            return;
        }
        let whole = self.b.exprs[self.b.value.0].span;
        let long = whole.hi.saturating_sub(whole.lo).max(1);
        while self.d.chance(self.often) {
            let i = self.items.len();
            let span = Span::new(whole.lo + i as u32 % long, whole.lo + i as u32 % long + 1);
            let x = self.recent(scope);
            let what = if matches!(x.leaf, Leaf::Value | Leaf::Length) && self.d.chance(25) {
                let ty = if x.leaf == Leaf::Length { Ty::USIZE } else { x.ty };
                scope.push(Seen { root: Root::Kept(i), whole: ty, steps: vec![], leaf: Leaf::Value, ty });
                What::Kept(x)
            } else {
                let mut said = self.said(x, scope);
                if self.d.chance(15) {
                    let y = self.recent(scope);
                    said = Said::Either(Box::new(said), Box::new(self.said(y, scope)));
                }
                What::Asked(said)
            };
            self.items.push(Item { block, at, what, span, gone: false });
        }
    }
    pub fn recent(&mut self, scope: &[Seen]) -> Seen {
        let from = if self.d.chance(50) { scope.len().saturating_sub(8) } else { 0 };
        self.d.pick(&scope[from..])
    }
    fn number(&mut self, t: IntTy) -> i128 {
        let (lo, hi) = bounds(t);
        let near = self.d.pick(&[-1, 0, 0, 0, 1]);
        let n = match self.d.weighted(&[50, 40, 5, 5]) {
            0 => self.d.pick(&[0, 0, 1, 1, 2, 3, 4]),
            1 => self.d.maybe(&self.numbers).unwrap_or(5) + near,
            2 => lo,
            _ => hi,
        };
        if n < lo || n > hi { 0 } else { n }
    }
    fn value(&mut self, t: Ty, scope: &[Seen]) -> Side {
        let of = |s: &&Seen| (s.leaf == Leaf::Value && s.ty == t) || (s.leaf == Leaf::Length && t == Ty::USIZE);
        let fitting: Vec<Seen> = scope.iter().filter(of).cloned().collect();
        let TyKind::Int(i) = t.kind() else { return self.d.maybe(&fitting).map_or(Side::Number(0), Side::Of) };
        if self.d.chance(45) {
            return Side::Number(self.number(i));
        }
        match self.d.maybe(&fitting) {
            Some(s) if self.d.chance(20) => Side::Next(s),
            Some(s) => Side::Of(s),
            None => Side::Number(self.number(i)),
        }
    }
    pub fn said(&mut self, x: Seen, scope: &[Seen]) -> Said {
        if matches!(x.leaf, Leaf::Is(_)) {
            return Said::Holds(x);
        }
        if x.leaf == Leaf::Length && self.d.chance(40) {
            let item = match x.ty.kind() {
                TyKind::Slice(t) => t,
                TyKind::Adt(_, &[t]) => t,
                TyKind::Str => Ty::U8,
                _ => Ty::ERROR,
            };
            if matches!(item.kind(), TyKind::Int(_)) && x.ty != Ty::STR {
                let at = self.value(Ty::USIZE, scope);
                let to = self.value(item, scope);
                let op = self.d.pick(&[BinOp::Eq, BinOp::Eq, BinOp::Ne, BinOp::Lt, BinOp::Le]);
                return Said::Compared(op, Side::Item(x, Box::new(at)), to, item);
            }
        }
        let t = if x.leaf == Leaf::Length { Ty::USIZE } else { x.ty };
        if t == Ty::BOOL && self.d.chance(50) {
            return Said::Holds(x);
        }
        let op = if t == Ty::BOOL { self.d.pick(&[BinOp::Eq, BinOp::Ne]) } else { self.d.pick(&[BinOp::Eq, BinOp::Eq, BinOp::Ne, BinOp::Lt, BinOp::Le, BinOp::Ge, BinOp::Gt]) };
        let y = self.value(t, scope);
        Said::Compared(op, Side::Of(x), y, t)
    }
}

pub struct Build<'a> {
    pub b: &'a mut Body,
    pub kept: Vec<Option<LocalId>>,
    pub span: Span,
}
impl Build<'_> {
    fn push(&mut self, kind: ExprKind, ty: Ty) -> ExprId {
        self.b.exprs.push(Expr { kind, ty, span: self.span })
    }
    fn place(&mut self, s: &Seen) -> Option<ExprId> {
        let l = match s.root {
            Root::Local(l) | Root::Before(l) => l,
            Root::Kept(i) => self.kept[i]?,
        };
        let mut e = self.push(ExprKind::Local(l), s.whole);
        for (i, t) in &s.steps {
            e = self.push(ExprKind::Field(e, *i), *t);
        }
        if let Root::Before(_) = s.root {
            let t = self.b.exprs[e].ty;
            e = self.push(ExprKind::Old(e), t);
        }
        Some(e)
    }
    fn listed(&mut self, s: &Seen) -> Option<ExprId> {
        let e = self.place(s)?;
        Some(match s.ty.kind() {
            TyKind::Adt(_, &[t]) => self.push(ExprKind::Coerce(Coercion::VecToSlice, e), Ty::slice(t)),
            TyKind::Adt(..) => self.push(ExprKind::Coerce(Coercion::StringToStr, e), Ty::STR),
            _ => e,
        })
    }
    fn seen(&mut self, s: &Seen) -> Option<ExprId> {
        match s.leaf {
            Leaf::Value => self.place(s),
            Leaf::Length => {
                let e = self.listed(s)?;
                Some(self.push(ExprKind::Len(e), Ty::USIZE))
            }
            Leaf::Is(variant) => {
                let e = self.place(s)?;
                let pat = self.b.pats.push(Pat { kind: PatKind::Variant { variant, fields: List::EMPTY }, ty: s.ty, span: self.span });
                Some(self.push(ExprKind::Is(e, Mode::Read, pat), Ty::BOOL))
            }
        }
    }
    fn number(&mut self, n: i128, t: Ty) -> ExprId {
        let kind = match t.kind() {
            TyKind::Bool => ExprKind::Bool(n != 0),
            TyKind::Char => ExprKind::Char(n as u32),
            _ => ExprKind::Int(n),
        };
        self.push(kind, t)
    }
    fn side(&mut self, s: &Side, t: Ty, given: &mut Vec<ExprId>) -> Option<ExprId> {
        Some(match s {
            Side::Of(s) => self.seen(s)?,
            Side::Number(n) => self.number(*n, t),
            Side::Next(s) => {
                let (x, one) = (self.seen(s)?, self.number(1, t));
                self.push(ExprKind::Binary(BinOp::Add, Overflow::Wrap, x, one), t)
            }
            Side::Item(list, at) => {
                let (i, len) = (self.side(at, Ty::USIZE, given)?, self.seen(list)?);
                given.push(self.push(ExprKind::Binary(BinOp::Lt, Overflow::Trap, i, len), Ty::BOOL));
                let (i, list) = (self.side(at, Ty::USIZE, given)?, self.listed(list)?);
                self.push(ExprKind::Index(list, i), t)
            }
        })
    }
    pub fn said(&mut self, s: &Said) -> Option<ExprId> {
        Some(match s {
            Said::Holds(s) => self.seen(s)?,
            Said::Compared(op, x, y, t) => {
                let mut given = vec![];
                let (x, y) = (self.side(x, *t, &mut given)?, self.side(y, *t, &mut given)?);
                let mut all = self.push(ExprKind::Binary(*op, Overflow::Trap, x, y), Ty::BOOL);
                for g in given {
                    let not = self.push(ExprKind::Unary(UnOp::Not, Overflow::Trap, g), Ty::BOOL);
                    all = self.push(ExprKind::Logic(LogicOp::Or, not, all), Ty::BOOL);
                }
                all
            }
            Said::Either(x, y) => {
                let (x, y) = (self.said(x)?, self.said(y)?);
                self.push(ExprKind::Logic(LogicOp::Or, x, y), Ty::BOOL)
            }
        })
    }
    fn statement(&mut self, w: &What, i: usize) -> Option<Stmt> {
        let kind = match w {
            What::Asked(s) => {
                let cond = self.said(s)?;
                let empty = ExprKind::Block { stmts: List::EMPTY, tail: ExprId::NONE };
                let (then, els) = (self.push(empty, Ty::UNIT), self.push(empty, Ty::UNIT));
                StmtKind::Expr(self.push(ExprKind::If { cond, then, els }, Ty::UNIT))
            }
            What::Kept(s) => {
                let init = self.seen(s)?;
                let ty = self.b.exprs[init].ty;
                let local = self.b.locals.push(Local { name: Symbol::intern(&format!("kept{i}")), ty, mutable: false, kind: LocalKind::Var, span: self.span });
                self.kept[i] = Some(local);
                let pat = self.b.pats.push(Pat { kind: PatKind::Bind { local, sub: PatId::NONE }, ty, span: self.span });
                StmtKind::Let { pat, init, els: ExprId::NONE, mode: Mode::Move }
            }
        };
        Some(Stmt { kind, span: self.span })
    }
}

impl Seen {
    pub fn show(&self, p: &Program, b: &Body) -> String {
        let mut out = match self.root {
            Root::Local(l) => b.locals[l].name.as_str().to_owned(),
            Root::Before(l) => format!("old {}", b.locals[l].name),
            Root::Kept(i) => format!("kept{i}"),
        };
        self.steps.iter().for_each(|s| out += &format!(".{}", s.0));
        match (self.leaf, self.ty.kind()) {
            (Leaf::Length, _) => out + ".len",
            (Leaf::Is(v), TyKind::Adt(d, _)) => format!("{out} is {}", p.adts[&d].variants[v as usize].name),
            _ => out,
        }
    }
}
impl Side {
    pub fn show(&self, p: &Program, b: &Body) -> String {
        match self {
            Side::Of(s) => s.show(p, b),
            Side::Number(n) => n.to_string(),
            Side::Next(s) => format!("{} +% 1", s.show(p, b)),
            Side::Item(s, at) => format!("{}[{}]", s.show(p, b), at.show(p, b)),
        }
    }
}
impl Said {
    pub fn show(&self, p: &Program, b: &Body) -> String {
        match self {
            Said::Compared(op, x, y, _) => format!("{} {op:?} {}", x.show(p, b), y.show(p, b)),
            Said::Holds(s) => s.show(p, b),
            Said::Either(x, y) => format!("{} or {}", x.show(p, b), y.show(p, b)),
        }
    }
}

impl Plan {
    fn probes(&self, p: &Program) -> Vec<Probe> {
        let b = &self.before;
        let mut out = vec![];
        for (i, x) in self.items.iter().enumerate().filter(|(_, x)| !x.gone) {
            let ExprKind::Block { stmts, .. } = b.exprs[x.block].kind else { unreachable!() };
            let near = b.stmts[stmts].get(x.at).map_or(b.exprs[x.block].span.hi, |s| s.span.lo);
            let what = match &x.what {
                What::Asked(s) => s.show(p, b),
                What::Kept(s) => format!("let kept{i} = {}", s.show(p, b)),
            };
            out.push(Probe { span: x.span, near, what: format!("{}: {what}", p.path(self.def)), is_promise: false });
        }
        out
    }
    fn body(&self) -> Box<Body> {
        let mut b = self.before.clone();
        let mut build = Build { b: &mut b, kept: vec![None; self.items.len()], span: Span::NONE };
        let mut made: Vec<(ExprId, usize, Stmt)> = vec![];
        for (i, x) in self.items.iter().enumerate().filter(|(_, x)| !x.gone) {
            build.span = x.span;
            if let Some(s) = build.statement(&x.what, i) {
                made.push((x.block, x.at, s));
            }
        }
        let mut blocks: Vec<ExprId> = made.iter().map(|m| m.0).collect();
        blocks.sort_unstable();
        blocks.dedup();
        for e in blocks {
            let ExprKind::Block { stmts, tail } = b.exprs[e].kind else { unreachable!() };
            let old = b.stmts[stmts].to_vec();
            let mut new = vec![];
            for at in 0..=old.len() {
                new.extend(made.iter().filter(|m| m.0 == e && m.1 == at).map(|m| m.2));
                new.extend(old.get(at).copied());
            }
            let stmts = b.stmts.extend(new);
            b.exprs[e].kind = ExprKind::Block { stmts, tail };
        }
        b
    }
    fn drops(&mut self, diags: &[&Diag], d: &mut Dice) {
        let mut found = false;
        for x in self.items.iter_mut().filter(|x| !x.gone) {
            if diags.iter().any(|d| d.span == x.span || d.labels.iter().any(|l| l.0 == x.span)) {
                (x.gone, found) = (true, true);
            }
        }
        if !found {
            self.items.iter_mut().for_each(|x| x.gone |= d.chance(50));
            if let Some(x) = self.items.iter_mut().find(|x| !x.gone) {
                x.gone = true;
            }
        }
    }
}

pub fn is_code(p: &Program, d: DefId) -> bool {
    p.defs[d].kind == DefKind::Fn && p.fns.get(&d).is_some_and(|s| s.flavor == FnFlavor::Normal) && !p.is_trusted(d) && p.body(d).is_some_and(|b| b.value.0.is_some())
}

pub struct Probe {
    pub span: Span,
    pub near: u32,
    pub what: String,
    pub is_promise: bool,
}

pub fn stated(p: &Program, own: &[DefId]) -> Vec<DefId> {
    let (mut found, mut todo): (Vec<DefId>, Vec<(DefId, ExprId)>) = (vec![], vec![]);
    for d in own {
        let Some(b) = p.body(*d) else { continue };
        todo.extend(b.requires.iter().chain(&b.ensures).map(|e| (*d, *e)));
        for s in &b.stmts.raw {
            match s.kind {
                StmtKind::Assert { cond, by } => todo.extend([(*d, cond), (*d, by)]),
                StmtKind::Assume(e) | StmtKind::Ghost(e) => todo.push((*d, e)),
                _ => {}
            }
        }
        for e in b.exprs.iter() {
            match e.kind {
                ExprKind::Loop { invariants, decreases, .. } | ExprKind::While { invariants, decreases, .. } => todo.extend(b.expr_lists[invariants].iter().chain(&b.expr_lists[decreases]).map(|e| (*d, *e))),
                ExprKind::For { invariants, .. } => todo.extend(b.expr_lists[invariants].iter().map(|e| (*d, *e))),
                _ => {}
            }
        }
        if !is_code(p, *d) {
            todo.push((*d, b.value.0));
        }
    }
    while let Some((d, e)) = todo.pop() {
        let Some(b) = p.body(d).filter(|_| e.is_some()) else { continue };
        if let ExprKind::Call { callee: Callee::Fn { def: f, .. }, .. } = b.exprs[e].kind
            && own.contains(&f)
            && !found.contains(&f)
        {
            found.push(f);
            todo.extend(p.body(f).map(|b| (f, b.value.0)));
        }
        children(b, e, &mut |c| todo.push((d, c)));
    }
    found
}

pub fn put_into(p: &mut Program, own: &[DefId], seed: u64) -> Vec<Probe> {
    let mut d = Dice::new(seed);
    let mut promised = if d.chance(70) { crate::promises::put_into(p, own, &mut d) } else { vec![] };
    let often = d.pick(&[15, 30, 45, 60]);
    let mut plans = vec![];
    let stated = stated(p, own);
    for def in own.iter().copied().filter(|d| is_code(p, *d) && !stated.contains(d)) {
        let before = Box::new(p.body(def).expect("this function has a body").clone());
        let mut w = Walk::over(p, &before, &mut d, often);
        let mut scope = vec![];
        before.params.iter().for_each(|l| w.enter(*l, &mut scope));
        w.walk(before.value.0, &scope);
        let items = w.items;
        plans.push(Plan { def, before, items });
    }
    let mut changed: Vec<usize> = (0..plans.len()).collect();
    for _ in 0..ROUNDS {
        changed.iter().for_each(|i| p.bodies[plans[*i].def] = Some(plans[*i].body().into()));
        let defs: Vec<DefId> = changed.iter().map(|i| plans[*i].def).collect();
        let found = dream_borrow::check_tracked(p, &defs).diags;
        changed.retain(|i| {
            let mine: Vec<&Diag> = found.iter().filter(|x| x.0 == plans[*i].def && x.1.is_error()).map(|x| &x.1).collect();
            if !mine.is_empty() {
                plans[*i].drops(&mine, &mut d);
            }
            !mine.is_empty()
        });
        if changed.is_empty() {
            break;
        }
    }
    changed.iter().for_each(|i| p.bodies[plans[*i].def] = Some(plans[*i].before.clone().into()));
    promised.extend(plans.iter().enumerate().filter(|(i, _)| !changed.contains(i)).flat_map(|(_, plan)| plan.probes(p)));
    promised
}
