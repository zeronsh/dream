use crate::explore::test_refinement;
use crate::tv;
use dream_base::hash::FxHasher;
use dream_ir::{Callee, FuncId, Function, Inst, Module, Term};
use std::collections::BTreeMap;
use std::hash::Hasher;
use std::sync::Mutex;

pub const RUNS: u32 = 16;

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Verdict {
    Proven,
    Tested(u32),
    Failed(String),
}

pub fn prove(m: &Module, before: &Function, after: &Function) -> Result<(), String> {
    tv::prove(m, before, after)
}

pub fn prove_same_slots(m: &Module, before: &Function, after: &Function) -> Result<(), String> {
    tv::prove_same_slots(m, before, after)
}

pub fn validate(m: &Module, id: FuncId, before: &Function, after: &Function) -> Verdict {
    if prove(m, before, after).is_ok() { Verdict::Proven } else { test(m, id, before, after) }
}

fn asks_for_room(m: &Module, f: &Function) -> bool {
    let grows = |c: Callee| matches!(c, Callee::Func(g) if m.decls[g].attrs.grows != 0);
    f.blocks.iter().any(|b| matches!(b.term, Term::Invoke { callee: c, .. } | Term::TailCall(c, _) if grows(c)) || b.insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Call(c, _) if grows(c))))
}

pub fn test(m: &Module, id: FuncId, before: &Function, after: &Function) -> Verdict {
    let mut h = FxHasher::default();
    h.write(m.decls[id].name.as_bytes());
    if asks_for_room(m, before) {
        return Verdict::Tested(0);
    }
    match test_refinement(m, id, before, after, h.finish(), RUNS) {
        Ok(runs) => Verdict::Tested(runs),
        Err(why) => Verdict::Failed(why),
    }
}

#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Counts {
    pub proven: u64,
    pub tested: u64,
    pub untested: u64,
    pub failed: u64,
}

#[derive(Default)]
pub struct Report {
    passes: Mutex<BTreeMap<String, Counts>>,
}

impl Report {
    pub fn check(&self, m: &Module, id: FuncId, pass: &str, before: &Function, after: &Function) -> Result<(), String> {
        let v = validate(m, id, before, after);
        let mut passes = self.passes.lock().unwrap();
        let c = passes.entry(pass.to_string()).or_default();
        match v {
            Verdict::Proven => c.proven += 1,
            Verdict::Tested(0) => c.untested += 1,
            Verdict::Tested(_) => c.tested += 1,
            Verdict::Failed(why) => {
                c.failed += 1;
                return Err(why);
            }
        }
        Ok(())
    }
    pub fn passes(&self) -> BTreeMap<String, Counts> {
        self.passes.lock().unwrap().clone()
    }
}

impl std::fmt::Display for Report {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        writeln!(f, "{:<16} {:>9} {:>9} {:>9} {:>9} {:>8}", "pass", "proven", "tested", "untested", "failed", "proven%")?;
        for (n, c) in self.passes() {
            let all = c.proven + c.tested + c.untested + c.failed;
            writeln!(f, "{n:<16} {:>9} {:>9} {:>9} {:>9} {:>8.1}", c.proven, c.tested, c.untested, c.failed, c.proven as f64 * 100.0 / all.max(1) as f64)?;
        }
        Ok(())
    }
}
