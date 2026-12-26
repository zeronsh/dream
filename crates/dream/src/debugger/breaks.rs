use super::machine::{self, BREAK, Registers};
use super::system::{Memory, TRAP, set_registers, step};
use super::tracee::Stepped;
use dream_lower::Memory as _;
use std::collections::HashMap;

#[derive(Default)]
pub struct Breaks {
    replaced: HashMap<u64, [u8; BREAK.len()]>,
}

impl Breaks {
    pub fn set(&mut self, at: u64, memory: &Memory) {
        let mut old = [0; BREAK.len()];
        if memory.read(at, &mut old) && old != BREAK && memory.write(at, BREAK) {
            self.replaced.insert(at, old);
        }
    }

    #[cfg(any(windows, target_os = "macos"))]
    pub fn set_all_again(&self, memory: &Memory) {
        let mut there = [0; BREAK.len()];
        for (at, old) in &self.replaced {
            if memory.read(*at, &mut there) && there == *old {
                memory.write(*at, BREAK);
            }
        }
    }

    pub fn is_set(&self, at: u64) -> bool {
        self.replaced.contains_key(&at)
    }

    pub fn pass(&self, pid: i32, at: u64, r: &mut Registers, memory: &Memory, again: bool) -> Stepped {
        memory.write(at, &self.replaced[&at]);
        r.set_pc(at);
        set_registers(pid, r);
        if !again {
            return Stepped::Done(None);
        }
        let stepped = if machine::raises(&self.replaced[&at]) { Stepped::Crashed(TRAP) } else { step(pid) };
        memory.write(at, BREAK);
        stepped
    }
}
