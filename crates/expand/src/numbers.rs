use crate::Options;
use crate::compile::{Compiler, TyLite};
use crate::eval::{Evaluator, Limits, STACK_SIZE};
use crate::value::{IntTy, Value};
use crate::world::{InVain, Layer, ModId, World};
use dream_ast::{Ast, Sheet, ExprId, ItemId};
use dream_base::alloc::on_a_heap_used_again;
use dream_base::{Diag, FxHashMap, SourceMap, Symbol};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, OnceLock};

const FUEL: i64 = 50_000_000;

pub struct Numbers {
    names: OnceLock<Layer>,
    looked_into: Mutex<Vec<(u32, ItemId)>>,
    missed: Mutex<Vec<u32>>,
    in_vain: Mutex<Vec<InVain>>,
    found: Mutex<FxHashMap<(u32, ExprId), Result<i128, Diag>>>,
    whole: bool,
    refused: AtomicBool,
}

impl Numbers {
    pub fn new(whole: bool) -> Numbers {
        Numbers { names: OnceLock::new(), looked_into: Mutex::default(), missed: Mutex::default(), in_vain: Mutex::default(), found: Mutex::default(), whole, refused: AtomicBool::new(false) }
    }
    pub fn refused(&self) -> bool {
        self.refused.load(Ordering::Relaxed)
    }
    pub fn looked_into(self) -> (Vec<(u32, ItemId)>, Vec<u32>, Vec<InVain>) {
        (self.looked_into.into_inner().unwrap(), self.missed.into_inner().unwrap(), self.in_vain.into_inner().unwrap())
    }

    pub fn integer(&self, asts: &[Sheet], sm: &SourceMap, ast: &Ast, e: ExprId, ty: Symbol) -> Result<i128, Diag> {
        let span = ast.exprs[e].span;
        let file = asts.iter().position(|a| a.is(ast));
        let Some(file) = file.filter(|_| self.whole) else {
            self.refused.store(true, Ordering::Relaxed);
            return Err(Diag::error("E0221", span, "this constant cannot be computed here"));
        };
        let key = (file as u32, e);
        if let Some(n) = self.found.lock().unwrap().get(&key) {
            return n.clone();
        }
        let names = self.names.get_or_init(|| World::new(asts, sm, &Layer::default()).into_layer());
        let mut world = World::new(asts, sm, names).noting_all();
        world.is_settled = true;
        let world = &world;
        let run = || {
            let mut ev = Evaluator::new(world);
            ev.begin(&Limits { fuel: FUEL, memory: Options::default().memory }, 0, ModId(file as u32), span);
            let want = IntTy::named(ty.as_str()).map_or(TyLite::Any, TyLite::Int);
            let f = Compiler::expression(&mut ev, ModId(file as u32), ast, e, want);
            match ev.call(&f, vec![]) {
                Ok(Value::Int(i)) => Ok(i.wide()),
                Ok(Value::Bool(b)) => Ok(b as i128),
                Ok(Value::Char(c)) => Ok(c as i128),
                Ok(v) => Err(Diag::error("E0221", span, format!("this must be a constant of type `{ty}`, but it is {}", ev.debug(&v)))),
                Err(c) => {
                    let d = ev.problem(c, "computing this constant", span);
                    let msg = d.msg.replace("this macro", "it").replace("than an expansion may", "than a constant may").replace("known to the macro", "known here").replace("the macro panicked", "it panicked").replace("macros are pure: the service", "the service").replace("is not available", "is not available at compile time").replace("at compile time at compile time", "at compile time");
                    Err(Diag { code: "E0221", msg, ..d })
                }
            }
        };
        let n = std::thread::scope(|s| {
            let worker = std::thread::Builder::new().name("constant".into()).stack_size(STACK_SIZE).spawn_scoped(s, move || on_a_heap_used_again(run)).expect("a thread for a constant");
            worker.join().unwrap_or_else(|why| std::panic::resume_unwind(why))
        });
        self.looked_into.lock().unwrap().extend(world.noted());
        self.missed.lock().unwrap().extend(world.missed());
        self.in_vain.lock().unwrap().extend(world.looked_for_in_vain());
        self.found.lock().unwrap().insert(key, n.clone());
        n
    }
}
