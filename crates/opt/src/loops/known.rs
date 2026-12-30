use super::scev::Nest;
use crate::pm::Body;
use crate::summary::Summary;
use dream_base::FxHashMap;
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{Block, Callee, FuncId, Function, Inst, Term};
use std::rc::Rc;

#[derive(Default)]
pub struct Callees {
    pub summaries: FxHashMap<FuncId, Summary>,
    pub traps_return: bool,
}

impl Callees {
    pub fn shows_memory(&self, op: &Inst) -> bool {
        self.traps_return
            && match *op {
                Inst::Call(Callee::Func(g), _) => self.summaries.get(&g).is_none_or(|s| s.fails.some()),
                Inst::Call(..) => true,
                op => op.may_trap(),
            }
    }
}

#[derive(Default)]
pub struct Known {
    cfg: Option<(Rc<Cfg>, Rc<Loops>)>,
    last: Option<(Rc<Cfg>, Rc<Loops>)>,
    nest: Option<Rc<Nest>>,
    closed: bool,
    callees: Rc<Callees>,
}

impl Known {
    pub fn of(b: &mut Body) -> Known {
        let cfg = Some((b.cfg(), b.loops()));
        let mut callees = Callees { traps_return: b.cx.opts.traps_return, ..Callees::default() };
        let mut add = |c: Callee| {
            if let Callee::Func(g) = c {
                callees.summaries.entry(g).or_insert_with(|| b.cx.summary(g).clone());
            }
        };
        for d in b.f.blocks.iter() {
            for i in &d.insts {
                if let Inst::Call(c, _) = b.f.insts[*i].op {
                    add(c);
                }
            }
            if let Term::Invoke { callee, .. } | Term::TailCall(callee, _) = d.term {
                add(callee);
            }
        }
        Known { cfg, last: None, nest: None, closed: false, callees: Rc::new(callees) }
    }
    pub fn anew(&self) -> Known {
        Known { callees: self.callees.clone(), ..Known::default() }
    }
    pub fn cfg(&mut self, f: &Function) -> (Rc<Cfg>, Rc<Loops>) {
        let last = self.last.take();
        self.cfg
            .get_or_insert_with(|| {
                if let Some(last) = last.filter(|(cfg, _)| cfg.is_still_of(f)) {
                    return last;
                }
                let cfg = Rc::new(Cfg::compute(f));
                let loops = Rc::new(Loops::compute(f, &cfg));
                (cfg, loops)
            })
            .clone()
    }
    pub fn nest(&mut self, f: &Function) -> Rc<Nest> {
        if self.nest.is_none() {
            let (cfg, loops) = self.cfg(f);
            self.nest = Some(Rc::new(Nest::with(f, cfg, loops, self.callees.clone())));
        }
        self.nest.clone().unwrap()
    }
    pub fn take(&mut self, f: &Function) -> Nest {
        self.nest(f);
        Rc::into_inner(self.nest.take().unwrap()).unwrap()
    }
    pub fn give(&mut self, n: Nest) {
        self.nest = Some(Rc::new(n));
    }
    pub fn insts(&mut self) {
        self.nest = None;
        self.closed = false;
    }
    pub fn blocks(&mut self) {
        *self = Known { last: self.cfg.take().or(self.last.take()), ..self.anew() };
    }
    pub fn absorb(&mut self, into: &[Block]) {
        self.insts();
        if let Some((cfg, loops)) = &mut self.cfg {
            Rc::make_mut(cfg).absorb(into);
            Rc::make_mut(loops).absorb(into);
        }
    }
    pub fn graph(self) -> Option<(Rc<Cfg>, Rc<Loops>)> {
        self.cfg.or(self.last)
    }
    pub fn closed(&self) -> bool {
        self.closed
    }
    pub fn close(&mut self) {
        self.closed = true;
    }
}
