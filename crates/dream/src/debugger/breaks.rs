use super::tracee::{Memory, Registers, Stepped, set_registers, step};
use dream_lower::Memory as _;
use std::collections::HashMap;

pub const BREAK: u8 = 0xcc;

#[derive(Default)]
pub struct Breaks {
    replaced: HashMap<u64, u8>,
}

impl Breaks {
    pub fn set(&mut self, at: u64, memory: &Memory) {
        let mut byte = [0];
        if memory.read(at, &mut byte) && byte[0] != BREAK && memory.write(at, &[BREAK]) {
            self.replaced.insert(at, byte[0]);
        }
    }

    pub fn is_set(&self, at: u64) -> bool {
        self.replaced.contains_key(&at)
    }

    pub fn pass(&self, pid: i32, at: u64, r: &mut Registers, memory: &Memory, again: bool) -> Stepped {
        memory.write(at, &[self.replaced[&at]]);
        r.set_pc(at);
        set_registers(pid, r);
        if !again {
            return Stepped::Done(None);
        }
        let stepped = step(pid);
        memory.write(at, &[BREAK]);
        stepped
    }
}
