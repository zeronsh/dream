use crate::memory::HostMem;
use crate::val::*;

const PAGE: u64 = 1 << 16;

pub fn plain(name: &str) -> &str {
    name.split_once('#').map_or(name, |n| n.0)
}

pub fn memory(mem: &mut dyn HostMem, name: &str, args: &[Val]) -> Option<Res<Vec<Val>>> {
    let answer = match plain(name) {
        "extern.memory.size@wasm" => 0,
        "extern.memory.grow@wasm" => match mem.alloc(args[0].w[0] * PAGE, PAGE) {
            Ok(at) => at / PAGE,
            Err(Stop::Memory) => u32::MAX as u64,
            Err(e) => return Some(Err(e)),
        },
        _ => return None,
    };
    Some(Ok(vec![Val::new(dream_ir::Type::I32, answer)]))
}
