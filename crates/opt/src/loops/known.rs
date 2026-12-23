use super::scev::Nest;
use dream_ir::{Block, Function};
use dream_ir::cfg::{Cfg, Loops};
use std::rc::Rc;

#[derive(Default)]
pub struct Known {
    cfg: Option<(Rc<Cfg>, Rc<Loops>)>,
    nest: Option<Rc<Nest>>,
    closed: bool,
}

impl Known {
    pub fn with(cfg: Rc<Cfg>, loops: Rc<Loops>) -> Known {
        Known { cfg: Some((cfg, loops)), nest: None, closed: false }
    }
    pub fn cfg(&mut self, f: &Function) -> (Rc<Cfg>, Rc<Loops>) {
        self.cfg
            .get_or_insert_with(|| {
                let cfg = Rc::new(Cfg::compute(f));
                let loops = Rc::new(Loops::compute(f, &cfg));
                (cfg, loops)
            })
            .clone()
    }
    pub fn nest(&mut self, f: &Function) -> Rc<Nest> {
        if self.nest.is_none() {
            let (cfg, loops) = self.cfg(f);
            self.nest = Some(Rc::new(Nest::with(f, cfg, loops)));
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
        *self = Known::default();
    }
    pub fn absorb(&mut self, into: &[Block]) {
        self.insts();
        if let Some((cfg, loops)) = &mut self.cfg {
            Rc::make_mut(cfg).absorb(into);
            Rc::make_mut(loops).absorb(into);
        }
    }
    pub fn closed(&self) -> bool {
        self.closed
    }
    pub fn close(&mut self) {
        self.closed = true;
    }
}
