use dream_cpu::{Feature, Features, Leaf};

static TEMPLATE: &[u8] = include_bytes!("start/x86_64.bin");

pub const SCRATCH_SIZE: u64 = 64 << 30;
pub const THREAD_BLOCK_SIZE: u64 = 16 * 8;
pub const SIGNAL_STACK_SIZE: u64 = 0x10000;

const NEEDS_SIZE: usize = 384;
const PARAMS_SIZE: usize = 32 + NEEDS_SIZE;
const SAVED_REGISTERS: u8 = 6;
const YMM_SAVED: u8 = 2;
const ZMM_SAVED: u8 = 7;
const END: u8 = 255;

pub struct Params {
    pub scratch_size: u64,
    pub thread_block: u32,
    pub signal_stack: u32,
    pub entry: u32,
    pub text_start: u32,
    pub trap_table: u32,
    pub file_names: u32,
    pub needs: Vec<u8>,
}

pub fn template() -> &'static [u8] {
    TEMPLATE
}

pub fn needs(compiled_for: &str, features: Features) -> Vec<u8> {
    let mut out = compiled_for.as_bytes().to_vec();
    out.push(0);
    let mut need = |word: u8, bit: u8, name: &str| {
        out.extend([word, bit]);
        out.extend(name.as_bytes());
        out.push(0);
    };
    for f in features.iter() {
        let (leaf, bit) = f.place();
        assert!(leaf != Leaf::Extended1, "the start-up code does not read this leaf");
        need(leaf as u8, bit, f.name());
    }
    need(SAVED_REGISTERS, YMM_SAVED, "a system that saves the AVX registers");
    if features.has(Feature::Avx512f) {
        need(SAVED_REGISTERS, ZMM_SAVED, "a system that saves the AVX-512 registers");
    }
    out.push(END);
    assert!(out.len() <= NEEDS_SIZE);
    out
}

pub fn patch(stub: &mut [u8], p: &Params) {
    let at = TEMPLATE.len() - PARAMS_SIZE;
    stub[at..at + 8].copy_from_slice(&p.scratch_size.to_le_bytes());
    for (i, v) in [p.thread_block, p.signal_stack, p.entry, p.text_start, p.trap_table, p.file_names].into_iter().enumerate() {
        stub[at + 8 + i * 4..][..4].copy_from_slice(&v.to_le_bytes());
    }
    stub[at + 32..][..p.needs.len()].copy_from_slice(&p.needs);
}

#[cfg(all(test, target_arch = "x86_64"))]
mod tests {
    use super::*;

    std::arch::global_asm!(include_str!("start/x86_64.s"), options(raw));

    unsafe extern "C" {
        static dream_start_begin: u8;
        static dream_start_params: u8;
        static dream_start_end: u8;
    }

    #[test]
    fn the_start_up_code_is_what_its_source_says() {
        let [begin, params, end] = [&raw const dream_start_begin, &raw const dream_start_params, &raw const dream_start_end];
        let assembled = unsafe { std::slice::from_raw_parts(begin, end as usize - begin as usize) };
        assert!(assembled == TEMPLATE, "assemble src/start/x86_64.s again and replace src/start/x86_64.bin");
        assert_eq!(end as usize - params as usize, PARAMS_SIZE);
    }
}
