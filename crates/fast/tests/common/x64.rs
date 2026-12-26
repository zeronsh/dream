use dream_ir::Module;
use dream_obj::Code;
use dream_validate::{Machine, Report};

pub const GUARDED: u32 = 11;
pub const UNMAPPED: u32 = 11;
pub const GETPID: i64 = if cfg!(target_os = "freebsd") { 20 } else { 39 };
pub const SWITCH: usize = 104;
pub const RESUME: usize = 48;
pub const LEFT_BEHIND: u32 = 56;

pub fn is_trap(code: &[u8]) -> bool {
    code.starts_with(&[0x0f, 0x0b])
}
pub fn check_debug_code(m: &Module, code: &[Option<Code>], report: &Report) -> Result<(), String> {
    Machine { m, code, helpers: &dream_fast::helpers(false), expand: Some(&|f| dream_fast::expand(f, false)), system: dream_obj::Target::host().os, halved: None }.check_all(report, "fast")
}
