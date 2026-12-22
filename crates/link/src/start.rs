use crate::Options;
use dream_cpu::{Feature, Leaf};
use dream_obj::{Arch, Os, Target};

static X86_64: &[u8] = include_bytes!("start/x86_64.bin");
static AARCH64: &[u8] = include_bytes!("start/aarch64.bin");

const SCRATCH_SIZE: u64 = 64 << 30;
pub const THREAD_BLOCK_SIZE: u64 = dream_ir::THREAD_BLOCK_WORDS as u64 * 8;
pub const SIGNAL_STACK_SIZE: u64 = 0x10000;
pub const IMPORTS: [&str; 7] = ["mmap", "mprotect", "getrlimit", "sigaltstack", "sigaction", "write", "_exit"];

const NEEDS_SIZE: usize = 384;
const X86_64_PARAMS: usize = 32 + NEEDS_SIZE;
const AARCH64_PARAMS: usize = 40 + 96;
const SAVED_REGISTERS: u8 = 6;
const YMM_SAVED: u8 = 2;
const ZMM_SAVED: u8 = 7;
const END: u8 = 255;

pub const SYSTEM_ON_ARM: u64 = 576;
pub const LEAVE_ON_ARM: u64 = 1108;
pub const CALL_WRITE_ON_ARM: u64 = 5;

pub struct Places {
    pub text: u64,
    pub text_size: u64,
    pub thread_block: u64,
    pub entry: u64,
    pub trap_table: u64,
    pub file_names: u64,
    pub imports: u64,
}

pub fn code(arch: Arch) -> &'static [u8] {
    match arch {
        Arch::X64 => X86_64,
        Arch::A64 => AARCH64,
    }
}

pub fn put(target: Target, p: &Places, options: &Options, out: &mut [u8]) {
    let code = code(target.arch);
    out.copy_from_slice(code);
    let signal_stack = p.thread_block + THREAD_BLOCK_SIZE;
    let params = match target.arch {
        Arch::X64 => {
            let mut params = SCRATCH_SIZE.to_le_bytes().to_vec();
            params.extend([p.thread_block, signal_stack, p.entry, p.text, p.trap_table, p.file_names].map(|v| (v as u32).to_le_bytes()).concat());
            params.extend(needs(target.arch, options));
            assert!(params.len() <= X86_64_PARAMS);
            params.resize(X86_64_PARAMS, 0);
            params
        }
        Arch::A64 => {
            let from_text = |v: u64| v.wrapping_sub(p.text) as i32;
            let is_macos = (target.os == Os::MacOs) as i32;
            let words = [is_macos, from_text(p.thread_block), from_text(signal_stack), from_text(p.entry), p.text_size as i32, from_text(p.trap_table), from_text(p.file_names), from_text(p.imports)];
            let mut params = words.map(i32::to_le_bytes).concat();
            params.extend(SCRATCH_SIZE.to_le_bytes());
            params.extend(needs(target.arch, options));
            assert!(params.len() <= AARCH64_PARAMS);
            params.resize(AARCH64_PARAMS, 0);
            params
        }
    };
    out[code.len() - params.len()..].copy_from_slice(&params);
}

fn needs(arch: Arch, options: &Options) -> Vec<u8> {
    let features = options.needs;
    let mut out = options.compiled_for.as_bytes().to_vec();
    out.push(0);
    let mut need = |word: u8, bit: u8, name: &str| {
        out.extend([word, bit]);
        out.extend(name.as_bytes());
        out.push(0);
    };
    for f in features.iter() {
        let (leaf, bit) = f.place();
        match arch {
            Arch::X64 => assert!(!matches!(leaf, Leaf::Extended1 | Leaf::Arm), "the start-up code does not read this leaf"),
            Arch::A64 if leaf != Leaf::Arm => continue,
            Arch::A64 => {}
        }
        need(leaf as u8, bit, f.name());
    }
    if arch == Arch::X64 {
        need(SAVED_REGISTERS, YMM_SAVED, "a system that saves the AVX registers");
        if features.has(Feature::Avx512f) {
            need(SAVED_REGISTERS, ZMM_SAVED, "a system that saves the AVX-512 registers");
        }
    }
    out.push(END);
    out
}

#[cfg(all(test, any(target_arch = "x86_64", target_arch = "aarch64")))]
mod tests {
    use super::*;

    #[cfg(target_arch = "x86_64")]
    std::arch::global_asm!(include_str!("start/x86_64.s"), options(raw));
    #[cfg(target_arch = "aarch64")]
    std::arch::global_asm!(include_str!("start/aarch64.s"), options(raw));

    #[cfg(target_arch = "x86_64")]
    fn assembled() -> (&'static [u8], usize) {
        unsafe extern "C" {
            static dream_start_begin: u8;
            static dream_start_params: u8;
            static dream_start_end: u8;
        }
        let [begin, params, end] = [&raw const dream_start_begin, &raw const dream_start_params, &raw const dream_start_end];
        (unsafe { std::slice::from_raw_parts(begin, end as usize - begin as usize) }, end as usize - params as usize)
    }

    #[cfg(target_arch = "aarch64")]
    fn assembled() -> (&'static [u8], usize) {
        unsafe extern "C" {
            static dream_start_begin: u8;
            static dream_start_sizes: [u32; 4];
        }
        let [size, params, system, leave] = unsafe { dream_start_sizes }.map(|n| n as usize);
        assert_eq!([system as u64, leave as u64], [SYSTEM_ON_ARM, LEAVE_ON_ARM]);
        assert_eq!(IMPORTS[CALL_WRITE_ON_ARM as usize], "write");
        (unsafe { std::slice::from_raw_parts(&raw const dream_start_begin, size) }, params)
    }

    #[test]
    fn the_start_up_code_is_what_its_source_says() {
        let (assembled, params) = assembled();
        let arch = Target::host().arch;
        assert!(assembled == code(arch), "assemble the source in src/start again and replace the .bin beside it");
        assert_eq!(params, [X86_64_PARAMS, AARCH64_PARAMS][arch as usize]);
    }
}
