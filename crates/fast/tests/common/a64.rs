use dream_ir::Module;
use dream_obj::Code;
use dream_validate::Report;

pub const GUARDED: u32 = if cfg!(target_os = "macos") { 10 } else { 11 };
pub const UNMAPPED: u32 = 11;
pub const GETPID: i64 = if cfg!(target_os = "macos") { 20 } else { 172 };
pub const SWITCH: usize = 208;
pub const RESUME: usize = 8;
pub const LEFT_BEHIND: u32 = 160;

pub fn is_trap(code: &[u8]) -> bool {
    u32::from_le_bytes(code[..4].try_into().unwrap()) >> 13 == 0xd43a_0000 >> 13
}
pub fn check_debug_code(_: &Module, code: &[Option<Code>], _: &Report) -> Result<(), String> {
    for c in code.iter().flatten() {
        if c.bytes.len() % 4 != 0 || c.traps.iter().any(|t| !is_trap(&c.bytes[t.0 as usize..])) {
            return Err("a trap or the end of the code is out of place".into());
        }
    }
    Ok(())
}
