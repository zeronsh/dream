use super::Grow;
use super::expr::{node, std};
use super::scope::Bind;
use crate::model::tree::*;
use crate::model::walk::Uses;
use std::rc::Rc;

pub struct Flow {
    pub chain: Chain,
    pub item: Ty,
    pub view: bool,
    pub origins: Vec<usize>,
    pub roots: Vec<usize>,
}

impl Grow {
    fn few(&mut self, ty: &Ty) -> Expr {
        let small = node(ty, Kind::Int(self.d.between(0, 9) as i128, false));
        if self.d.chance(55) {
            return small;
        }
        let places = self.paths(false, &|t| t == ty);
        let Some(p) = self.d.maybe(&places) else { return small };
        let e = self.place(&p);
        node(ty, Kind::Binary(BinOp::And, Box::new(e), Box::new(node(ty, Kind::Int(self.d.pick(&[3, 7, 15]), false)))))
    }

    pub fn range(&mut self) -> (Ty, Expr, Expr, bool) {
        let ty = if self.d.chance(40) { Ty::USIZE } else { self.int_ty() };
        let mut from = if self.d.chance(70) { node(&ty, Kind::Int(0, false)) } else { self.few(&ty) };
        let to = if ty == Ty::USIZE && self.d.chance(40) {
            let places = self.paths(false, &|t| matches!(t, Ty::Vec(_) | Ty::Slice(_) | Ty::Array(..) | Ty::Str));
            match self.d.maybe(&places) {
                Some(p) => {
                    let e = self.place(&p);
                    std(Std::Len, &ty, vec![Arg::Read(e)])
                }
                None => self.few(&ty),
            }
        } else {
            self.few(&ty)
        };
        if let Kind::Int(x, _) = from.kind {
            from.kind = Kind::Int(x, true);
        }
        (ty, from, to, self.d.chance(25))
    }

    pub fn run_of(&mut self, g: usize) -> Option<Flow> {
        let params: Vec<(Mode, Ty)> = self.p.functions[g].params.iter().map(|p| (p.mode, p.ty.clone())).collect();
        let item = self.p.functions[g].ret.clone();
        if !self.available(&params) {
            return None;
        }
        let args = self.args(&params, false, 0)?;
        let call = node(&Ty::Unit, Kind::Call(Callee::Function(g, vec![]), args, Handle::Plain));
        let roots = self.origins(&call);
        let mut chain = Chain { source: Source::Generator(Box::new(call)), adapters: vec![] };
        if self.d.chance(70) {
            chain.adapters.push(Adapter::Take(node(&Ty::USIZE, Kind::Int(self.d.between(0, 12) as i128, false))));
        }
        Some(Flow { chain, item, view: false, origins: vec![], roots })
    }

    fn source(&mut self, d: usize) -> Flow {
        let bare = |source| Chain { source, adapters: vec![] };
        let generators: Vec<usize> = (0..self.f.functions).filter(|f| self.p.functions[*f].yields && self.allowed(&self.p.functions[*f].effects)).collect();
        if d > 0
            && self.d.chance(25)
            && let Some(g) = self.d.maybe(&generators)
        {
            if let Some(flow) = self.run_of(g) {
                return flow;
            }
        }
        if self.d.chance(65) {
            let places = self.paths(false, &|t| matches!(t, Ty::Vec(_) | Ty::Slice(_) | Ty::Array(..) | Ty::Str | Ty::Text));
            if let Some(p) = self.d.maybe(&places) {
                let e = self.place(&p);
                let origins = self.origins(&e);
                let roots = origins.clone();
                let boxed = Box::new(e.clone());
                let (source, item) = match &e.ty {
                    Ty::Str | Ty::Text if self.d.chance(50) => (Source::Characters(boxed), Ty::Char),
                    Ty::Str | Ty::Text => (Source::Bytes(boxed), Ty::Int(IntTy::U8)),
                    Ty::Vec(t) | Ty::Slice(t) | Ty::Array(t, _) => match self.d.below(6) {
                        0 => (Source::Windows(boxed, self.d.between(1, 3)), Ty::Slice(t.clone())),
                        1 => (Source::Backwards(boxed), (**t).clone()),
                        _ => (Source::Elements(boxed), (**t).clone()),
                    },
                    _ => unreachable!("only sequences were picked"),
                };
                let view = !self.p.copies(&item) || self.p.views(&item);
                return Flow { chain: bare(source), item, view, origins, roots };
            }
        }
        let (item, a, b, inclusive) = self.range();
        let source = if self.d.chance(20) { Source::Reversed(Box::new(a), Box::new(b)) } else { Source::Range(Box::new(a), Box::new(b), inclusive) };
        Flow { chain: bare(source), item, view: false, origins: vec![], roots: vec![] }
    }

    pub fn flow(&mut self, want: Option<&Ty>, d: usize) -> Flow {
        let flow = self.source(d);
        self.flow_from(flow, want, d)
    }

    pub fn flow_from(&mut self, mut flow: Flow, want: Option<&Ty>, d: usize) -> Flow {
        let roots = flow.roots.clone();
        self.frozen(&roots, |g| {
            for _ in 0..g.d.weighted(&[35, 40, 20, 5]) {
                g.adapt(&mut flow, d);
            }
            if let Some(ty) = want
                && (flow.item != *ty || flow.view)
            {
                let l = g.on(&flow, Some(ty), d);
                flow.chain.adapters.push(Adapter::Map(l));
                flow.item = ty.clone();
                flow.view = false;
            }
        });
        flow
    }

    pub fn on(&mut self, flow: &Flow, ret: Option<&Ty>, d: usize) -> Rc<Lambda> {
        let annotated = !flow.view && self.d.chance(15);
        self.lambda(&[(flow.item.clone(), Mode::Read, flow.view)], &flow.origins, annotated, ret, d.min(2))
    }

    fn adapt(&mut self, flow: &mut Flow, d: usize) {
        let small = |g: &mut Self| node(&Ty::USIZE, Kind::Int(g.d.between(0, 6) as i128, false));
        let adapter = match self.d.weighted(&[22, 16, 8, 6, 8, 5, 8, 7, 5, 6, 5, 6, 4, 5]) {
            0 => {
                let ty = self.plain_ty();
                let l = self.on(flow, Some(&ty), d);
                flow.item = ty;
                flow.view = false;
                Adapter::Map(l)
            }
            1 => Adapter::Filter(self.on(flow, Some(&Ty::Bool), d)),
            2 => {
                let ty = self.plain_ty();
                let l = self.on(flow, Some(&ty.clone().option()), d);
                flow.item = ty;
                flow.view = false;
                Adapter::FilterMap(l)
            }
            3 => {
                let inner = self.turning(|g| {
                    g.scoped(|g| {
                        let l = g.declare(&flow.item, Bind::View, flow.origins.clone());
                        if !matches!(flow.item, Ty::Int(_) | Ty::Bool | Ty::Char | Ty::Float | Ty::Single) {
                            g.hold_hidden(l);
                        }
                        let inner = g.calmly(|g| {
                            let (item, a, b, inclusive) = g.range();
                            let source = Flow { chain: Chain { source: Source::Range(Box::new(a), Box::new(b), inclusive), adapters: vec![] }, item, view: false, origins: vec![], roots: vec![] };
                            let to = g.plain_ty();
                            let map = g.on(&source, Some(&to), 1);
                            Flow { chain: Chain { adapters: vec![Adapter::Map(map)], ..source.chain }, item: to, ..source }
                        });
                        (l, inner)
                    })
                });
                let lambda = Lambda { params: vec![(Mode::Read, inner.0, flow.item.clone())], body: Block::default(), annotated: false };
                flow.item = inner.1.item;
                flow.view = false;
                Adapter::FlatMap(Rc::new(lambda), Rc::new(inner.1.chain))
            }
            4 => Adapter::TakeWhile(self.on(flow, Some(&Ty::Bool), d)),
            5 => Adapter::SkipWhile(self.on(flow, Some(&Ty::Bool), d)),
            6 => Adapter::Take(small(self)),
            7 => Adapter::Skip(small(self)),
            8 => Adapter::StepBy(self.d.between(1, 4)),
            9 if !flow.view => {
                flow.item = Ty::Tuple(vec![Ty::USIZE, flow.item.clone()]);
                Adapter::Enumerate
            }
            10 if !flow.view && d > 0 => {
                let item = flow.item.clone();
                let other = self.calmly(|g| g.flow(Some(&item), d - 1));
                flow.roots.extend(other.roots);
                Adapter::Append(other.chain)
            }
            11 if !flow.view && d > 0 => {
                let ty = self.plain_ty();
                let other = self.calmly(|g| g.flow(Some(&ty), d - 1));
                flow.roots.extend(other.roots);
                flow.item = Ty::Tuple(vec![flow.item.clone(), ty]);
                Adapter::Zip(other.chain)
            }
            12 if !flow.view && self.p.ordered(&flow.item) && self.p.copies(&flow.item) => Adapter::Dedup,
            13 if !flow.view => {
                let state = self.plain_ty();
                let ty = self.plain_ty();
                let start = self.calmly(|g| g.own(&state, false, d.min(1)));
                let l = self.lambda(&[(state, Mode::Mut, false), (flow.item.clone(), Mode::Read, false)], &[], false, Some(&ty.clone().option()), d.min(2));
                flow.item = ty;
                Adapter::Scan(start, l)
            }
            _ => return,
        };
        flow.chain.adapters.push(adapter);
    }

    fn consumed(&mut self, ty: &Ty, flow: Flow, sink: Sink) -> Option<Expr> {
        if Uses::tangled_chain(&flow.chain, Some(&sink)) || flow.roots.iter().any(|l| Uses::of_sink(&sink).changed.contains(l)) {
            return None;
        }
        Some(node(ty, Kind::Chain(Box::new(flow.chain), Box::new(sink))))
    }

    pub fn collected(&mut self, ty: &Ty, item: &Ty, d: usize) -> Option<Expr> {
        let flow = self.flow(Some(item), d);
        self.consumed(ty, flow, Sink::Collect)
    }

    pub fn summed(&mut self, ty: &Ty, d: usize) -> Option<Expr> {
        if *ty == Ty::USIZE && self.d.chance(40) {
            let flow = self.flow(None, d);
            return self.consumed(ty, flow, Sink::Count);
        }
        if self.d.chance(50) {
            let flow = self.flow(Some(ty), d);
            let sink = if self.d.chance(75) { Sink::Sum } else { Sink::Product };
            return self.consumed(ty, flow, sink);
        }
        let flow = self.flow(None, d);
        let start = self.calmly(|g| g.own(ty, false, d.min(1)));
        let roots = flow.roots.clone();
        let params = [(ty.clone(), Mode::Read, false), (flow.item.clone(), Mode::Read, flow.view)];
        let l = self.frozen(&roots, |g| g.lambda(&params, &flow.origins, false, Some(ty), d.min(2)));
        self.consumed(ty, flow, Sink::Fold(start, l))
    }

    pub fn tested(&mut self, d: usize) -> Expr {
        let flow = self.flow(None, d);
        let roots = flow.roots.clone();
        let l = self.frozen(&roots, |g| g.on(&flow, Some(&Ty::Bool), d));
        let sink = if self.d.chance(50) { Sink::Any(l) } else { Sink::All(l) };
        self.consumed(&Ty::Bool, flow, sink).unwrap_or(node(&Ty::Bool, Kind::Bool(true)))
    }

    pub fn found(&mut self, ty: &Ty, t: &Ty, d: usize) -> Option<Expr> {
        if self.p.views(t) || !self.heapless(t) {
            return None;
        }
        if *t == Ty::USIZE && self.d.chance(50) {
            let flow = self.flow(None, d);
            let roots = flow.roots.clone();
            let l = self.frozen(&roots, |g| g.on(&flow, Some(&Ty::Bool), d));
            return self.consumed(ty, flow, Sink::Position(l));
        }
        let flow = self.flow(Some(t), d);
        let sink = match self.d.below(6) {
            0 | 1 if self.p.ordered(t) && self.p.copies(t) => self.d.pick(&[Sink::Min, Sink::Max]),
            2 => Sink::Last,
            3 => Sink::Nth(node(&Ty::USIZE, Kind::Int(self.d.below(5) as i128, false))),
            4 if self.p.copies(t) => {
                let roots = flow.roots.clone();
                Sink::Find(self.frozen(&roots, |g| g.on(&flow, Some(&Ty::Bool), d)))
            }
            _ => Sink::First,
        };
        self.consumed(ty, flow, sink)
    }

    pub fn each(&mut self, d: usize) -> Option<Expr> {
        let flow = self.flow(None, d);
        let roots = flow.roots.clone();
        let l = self.frozen(&roots, |g| g.on(&flow, None, d));
        self.consumed(&Ty::Unit, flow, Sink::Each(l))
    }
}
