use dream_ir::Module;
use dream_obj::Code;
use dream_validate::Report;

pub const GUARDED: u32 = 11;
pub const UNMAPPED: u32 = 11;
pub const GETPID: i64 = 172;
pub const SWITCH: usize = 192;
pub const RESUME: usize = 8;
pub const LEFT_BEHIND: u32 = 184;

pub fn is_trap(code: &[u8]) -> bool {
    code.starts_with(&[0, 0])
}
pub fn check_debug_code(_: &Module, code: &[Option<Code>], _: &Report) -> Result<(), String> {
    for c in code.iter().flatten() {
        let starts: Vec<u32> = dream_rv64::decode::instructions(&c.bytes).map(|i| i.0).collect();
        if c.traps.iter().any(|t| starts.binary_search(&t.0).is_err() || !is_trap(&c.bytes[t.0 as usize..])) {
            return Err("a trap is out of place".into());
        }
    }
    Ok(())
}
