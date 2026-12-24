use super::tree::*;
use std::rc::Rc;

pub trait Visit {
    fn expr(&mut self, _: &mut Expr) {}
    fn stmt(&mut self, _: &mut Stmt) {}
    fn block(&mut self, _: &mut Block) {}
    fn arms(&mut self, _: &mut Vec<Arm>) {}
    fn chain(&mut self, _: &mut Chain) {}
}

pub fn program(p: &mut Program, v: &mut dyn Visit) {
    for t in &mut p.types {
        if let Body::Struct(fields) = &mut t.body {
            fields.iter_mut().filter_map(|f| f.default.as_mut()).for_each(|e| expr(e, v));
        }
    }
    p.consts.iter_mut().for_each(|c| expr(&mut c.value, v));
    p.functions.iter_mut().filter_map(|f| f.requires.as_mut()).for_each(|e| expr(e, v));
    bodies(p).into_iter().for_each(|b| block(b, v));
}

pub fn bodies(p: &mut Program) -> Vec<&mut Block> {
    let mut all: Vec<&mut Block> = vec![];
    all.extend(p.traits.iter_mut().flat_map(|t| &mut t.methods).filter_map(|m| m.default.as_mut()).map(|f| &mut f.body));
    all.extend(p.impls.iter_mut().flat_map(|i| &mut i.methods).flatten().map(|f| &mut f.body));
    all.extend(p.froms.iter_mut().map(|f| &mut f.body.body));
    all.extend(p.operators.iter_mut().map(|f| &mut f.body.body));
    all.extend(p.handlers.iter_mut().flat_map(|h| &mut h.methods).map(|f| &mut f.body));
    all.extend(p.functions.iter_mut().map(|f| &mut f.body));
    all
}

pub fn block(b: &mut Block, v: &mut dyn Visit) {
    v.block(b);
    b.stmts.iter_mut().for_each(|s| stmt(s, v));
    if let Some(e) = &mut b.tail {
        expr(e, v);
    }
}

fn pieces(ps: &mut [Piece], v: &mut dyn Visit) {
    for p in ps {
        if let Piece::Show(e, _) = p {
            expr(e, v);
        }
    }
}

pub fn stmt(s: &mut Stmt, v: &mut dyn Visit) {
    v.stmt(s);
    match s {
        Stmt::Let { init, otherwise, .. } => {
            expr(init, v);
            otherwise.iter_mut().for_each(|b| block(b, v));
        }
        Stmt::Assign { place, value, .. } => {
            expr(place, v);
            expr(value, v);
        }
        Stmt::AssignParts(places, e) => {
            expr(e, v);
            places.iter_mut().for_each(|e| expr(e, v));
        }
        Stmt::Expr(e) | Stmt::Give(_, e) | Stmt::Return(Some(e)) | Stmt::Fail(e) | Stmt::Yield(e) | Stmt::Defer(e) | Stmt::Assert(e) => expr(e, v),
        Stmt::While { cond, body, .. } => {
            expr(cond, v);
            block(body, v);
        }
        Stmt::Loop { body, .. } | Stmt::Scope(body) => block(body, v),
        Stmt::For { over, body, .. } => {
            match over {
                Over::Range(a, b, _) => {
                    expr(a, v);
                    expr(b, v);
                }
                Over::Elements(e) | Over::Exclusive(e) => expr(e, v),
                Over::Chain(c) | Over::Stepped(c) => chain(c, v),
            }
            block(body, v);
        }
        Stmt::Provide { fields, borrowed, .. } => {
            fields.iter_mut().for_each(|e| expr(e, v));
            borrowed.iter_mut().for_each(|e| expr(e, v));
        }
        Stmt::Print(ps) => pieces(ps, v),
        Stmt::Return(None) | Stmt::Break(_) | Stmt::Continue(_) | Stmt::ProvideMemory(_) | Stmt::Pause => {}
    }
}

fn lambda(l: &mut Rc<Lambda>, v: &mut dyn Visit) {
    block(&mut Rc::make_mut(l).body, v);
}

fn arms(all: &mut Vec<Arm>, v: &mut dyn Visit) {
    v.arms(all);
    for a in all {
        a.guard.iter_mut().for_each(|g| expr(g, v));
        block(&mut a.body, v);
    }
}

pub fn chain(c: &mut Chain, v: &mut dyn Visit) {
    v.chain(c);
    match &mut c.source {
        Source::Range(a, b, _) | Source::Reversed(a, b) => {
            expr(a, v);
            expr(b, v);
        }
        Source::Elements(e) | Source::Backwards(e) | Source::Characters(e) | Source::Bytes(e) | Source::Generator(e) | Source::Windows(e, _) => expr(e, v),
    }
    for a in &mut c.adapters {
        match a {
            Adapter::Map(l) | Adapter::Filter(l) | Adapter::FilterMap(l) | Adapter::TakeWhile(l) | Adapter::SkipWhile(l) => lambda(l, v),
            Adapter::FlatMap(l, inner) => {
                lambda(l, v);
                chain(Rc::make_mut(inner), v);
            }
            Adapter::Take(e) | Adapter::Skip(e) => expr(e, v),
            Adapter::Append(c) | Adapter::Zip(c) => chain(c, v),
            Adapter::Scan(e, l) => {
                expr(e, v);
                lambda(l, v);
            }
            Adapter::StepBy(_) | Adapter::Enumerate | Adapter::Dedup => {}
        }
    }
}

fn sink(s: &mut Sink, v: &mut dyn Visit) {
    match s {
        Sink::Nth(e) => expr(e, v),
        Sink::Any(l) | Sink::All(l) | Sink::Find(l) | Sink::Position(l) | Sink::Each(l) => lambda(l, v),
        Sink::Fold(e, l) => {
            expr(e, v);
            lambda(l, v);
        }
        Sink::Count | Sink::Sum | Sink::Product | Sink::Min | Sink::Max | Sink::First | Sink::Last | Sink::Collect => {}
    }
}

fn args(all: &mut [Arg], v: &mut dyn Visit) {
    for a in all {
        match a {
            Arg::Read(e) | Arg::Mut(e) | Arg::Move(e) => expr(e, v),
            Arg::Lambda(l) => lambda(l, v),
        }
    }
}

pub fn expr(e: &mut Expr, v: &mut dyn Visit) {
    v.expr(e);
    match &mut e.kind {
        Kind::Text(ps) => pieces(ps, v),
        Kind::Field(a, _) | Kind::Unary(_, a) | Kind::Cast(a) | Kind::Is(a, _) | Kind::Repeated(a, _) | Kind::Some(a) | Kind::Ok(a) | Kind::Err(a) | Kind::Clone(a) | Kind::Propagate(a) => expr(a, v),
        Kind::Index(a, b) | Kind::Binary(_, a, b) => {
            expr(a, v);
            expr(b, v);
        }
        Kind::Slice(a, x, y, _) => {
            expr(a, v);
            x.iter_mut().chain(y).for_each(|e| expr(e, v));
        }
        Kind::If(c, a, b) => {
            expr(c, v);
            block(a, v);
            b.iter_mut().for_each(|b| block(b, v));
        }
        Kind::Match(a, all) | Kind::MatchMut(a, all) => {
            expr(a, v);
            arms(all, v);
        }
        Kind::Block(b) | Kind::LoopValue(b, _) => block(b, v),
        Kind::VecRepeated(a, n) => {
            expr(a, v);
            expr(n, v);
        }
        Kind::Items(c, _) => chain(c, v),
        Kind::Tuple(es) | Kind::List(es) | Kind::Variant(_, es) => es.iter_mut().for_each(|e| expr(e, v)),
        Kind::Struct(given, base) => {
            given.iter_mut().for_each(|(_, e)| expr(e, v));
            base.iter_mut().for_each(|e| expr(e, v));
        }
        Kind::Call(_, all, handle) => {
            args(all, v);
            match handle {
                Handle::Else(b) | Handle::CatchAll(_, b) => block(b, v),
                Handle::Catch(all) => arms(all, v),
                Handle::Plain | Handle::Question | Handle::Convert(_) | Handle::Try => {}
            }
        }
        Kind::Std(_, all) => args(all, v),
        Kind::Both(a, b) => {
            lambda(a, v);
            lambda(b, v);
        }
        Kind::Called { held, .. } => lambda(held, v),
        Kind::Spawned(l, b) => {
            lambda(l, v);
            block(b, v);
        }
        Kind::MapTasks(e, _, l) => {
            expr(e, v);
            lambda(l, v);
        }
        Kind::ElseValue(a, b) => {
            expr(a, v);
            block(b, v);
        }
        Kind::Chain(c, sink) => {
            chain(c, v);
            self::sink(sink, v);
        }
        Kind::Int(..) | Kind::Bool(_) | Kind::Char(_) | Kind::Float(_) | Kind::Str(_) | Kind::Unit | Kind::Local(_) | Kind::Moved(_) | Kind::Const(_) | Kind::None | Kind::EmptyMap => {}
    }
}

#[derive(Default, Debug)]
pub struct Uses {
    pub named: Vec<usize>,
    pub changed: Vec<usize>,
    pub moved: Vec<usize>,
}
impl Uses {
    pub fn of(e: &Expr) -> Uses {
        let mut u = Uses::default();
        expr(&mut e.clone(), &mut u);
        u
    }
    pub fn of_arg(a: &Arg) -> Uses {
        let mut u = Uses::default();
        args(std::slice::from_mut(&mut a.clone()), &mut u);
        u.changed_by(std::slice::from_ref(a));
        u
    }
    pub fn of_chain(c: &Chain) -> Uses {
        let mut u = Uses::default();
        chain(&mut c.clone(), &mut u);
        u
    }
    pub fn of_sink(sink: &Sink) -> Uses {
        let mut u = Uses::default();
        self::sink(&mut sink.clone(), &mut u);
        u
    }
    pub fn tangled_chain(c: &Chain, sink: Option<&Sink>) -> bool {
        let mut parts = vec![Uses::of_chain(&Chain { source: c.source.clone(), adapters: vec![] })];
        for a in &c.adapters {
            let nothing = Source::Range(Box::new(Expr { ty: Ty::Unit, kind: Kind::Unit }), Box::new(Expr { ty: Ty::Unit, kind: Kind::Unit }), false);
            parts.push(Uses::of_chain(&Chain { source: nothing, adapters: vec![a.clone()] }));
        }
        parts.extend(sink.map(Uses::of_sink));
        let clash = |i: usize, j: usize| i != j && parts[i].changed.iter().chain(&parts[i].moved).any(|l| parts[j].named.contains(l));
        (0..parts.len()).any(|i| (0..parts.len()).any(|j| clash(i, j)))
    }
    pub fn ends_with_the_statement(a: &Arg) -> bool {
        let mut t = Temporary(false);
        if !matches!(a, Arg::Lambda(_)) {
            args(std::slice::from_mut(&mut a.clone()), &mut t);
        }
        t.0
    }
    pub fn has_temporaries(e: &Expr) -> bool {
        let mut t = Temporary(false);
        expr(&mut e.clone(), &mut t);
        t.0
    }
    pub fn chain_has_temporaries(c: &Chain) -> bool {
        let mut t = Temporary(false);
        chain(&mut c.clone(), &mut t);
        t.0
    }
    pub fn takes(&self, l: usize) -> bool {
        self.changed.contains(&l) || self.moved.contains(&l)
    }
    fn changed_by(&mut self, args: &[Arg]) {
        for a in args {
            if let Arg::Mut(e) = a {
                self.changed.extend(root(e));
            }
        }
    }
}
pub fn has_chains(e: &Expr) -> bool {
    let mut c = Chains(false);
    expr(&mut e.clone(), &mut c);
    c.0
}
struct Chains(bool);
impl Visit for Chains {
    fn chain(&mut self, _: &mut Chain) {
        self.0 = true;
    }
}
pub fn speaks_of_parts(e: &Expr) -> bool {
    let mut p = Parts(false);
    expr(&mut e.clone(), &mut p);
    p.0
}
struct Parts(bool);
impl Visit for Parts {
    fn expr(&mut self, e: &mut Expr) {
        self.0 |= matches!(e.kind, Kind::Index(..) | Kind::Slice(..) | Kind::Call(..) | Kind::Std(..) | Kind::Chain(..) | Kind::Binary(BinOp::Div | BinOp::Rem | BinOp::Shl | BinOp::Shr, ..));
    }
}
pub fn names_only_numbers_beside(e: &Expr, whole: Option<usize>) -> bool {
    let mut n = Numbers { whole, only: true };
    expr(&mut e.clone(), &mut n);
    n.only
}
struct Numbers {
    whole: Option<usize>,
    only: bool,
}
impl Visit for Numbers {
    fn expr(&mut self, e: &mut Expr) {
        if let Kind::Local(l) | Kind::Moved(l) = e.kind {
            self.only &= Some(l) != self.whole && matches!(e.ty, Ty::Int(_) | Ty::Bool | Ty::Char | Ty::Float | Ty::Single);
        }
    }
}
struct Temporary(bool);
impl Visit for Temporary {
    fn expr(&mut self, e: &mut Expr) {
        let place = matches!(e.kind, Kind::Local(_) | Kind::Moved(_) | Kind::Field(..) | Kind::Index(..) | Kind::Const(_));
        let list = matches!((&e.kind, &e.ty), (Kind::List(es), Ty::Slice(_)) if !es.is_empty());
        self.0 |= matches!(e.kind, Kind::Text(_)) || list || !place && matches!(e.ty, Ty::Text | Ty::Vec(_) | Ty::Map(..));
    }
}

pub fn leaves(b: &Block) -> bool {
    b.stmts.iter().any(departs) || b.tail.as_ref().is_some_and(|e| never(e))
}
pub fn departs(s: &Stmt) -> bool {
    match s {
        Stmt::Return(_) | Stmt::Fail(_) | Stmt::Give(..) | Stmt::Break(_) | Stmt::Continue(_) => true,
        Stmt::Let { init, .. } => never(init),
        Stmt::Expr(e) => never(e),
        Stmt::Scope(b) => leaves(b),
        _ => false,
    }
}
pub fn never(e: &Expr) -> bool {
    match &e.kind {
        Kind::If(c, a, b) => never(c) || leaves(a) && b.as_ref().is_some_and(leaves),
        Kind::Match(e, arms) | Kind::MatchMut(e, arms) => never(e) || arms.iter().all(|a| leaves(&a.body)),
        Kind::Block(b) => leaves(b),
        _ => false,
    }
}

impl Visit for Uses {
    fn expr(&mut self, e: &mut Expr) {
        match &e.kind {
            Kind::Local(l) => self.named.push(*l),
            Kind::Moved(l) => {
                self.named.push(*l);
                self.moved.push(*l);
            }
            Kind::Called { takes, .. } => self.moved.extend(takes),
            Kind::MatchMut(place, _) => self.changed.extend(root(place)),
            Kind::Call(_, args, _) | Kind::Std(_, args) => self.changed_by(args),
            _ => {}
        }
    }
    fn stmt(&mut self, s: &mut Stmt) {
        if let Stmt::Assign { place: e, .. } | Stmt::For { over: Over::Exclusive(e), .. } | Stmt::Provide { borrowed: Some(e), .. } = s {
            self.changed.extend(root(e));
        }
        if let Stmt::AssignParts(places, _) = s {
            self.changed.extend(places.iter().filter_map(root));
        }
    }
}

pub fn root(e: &Expr) -> Option<usize> {
    match &e.kind {
        Kind::Local(l) => Some(*l),
        Kind::Field(b, _) | Kind::Index(b, _) | Kind::Slice(b, ..) => root(b),
        _ => None,
    }
}
