use crate::Options;
use dream_cpu::{Feature, Features, Leaf};
use dream_obj::{Arch, Form, Os, RelocKind, Target};

static X86_64: &[u8] = include_bytes!("start/x86_64.bin");
static X86_64_HOSTED: &[u8] = include_bytes!("start/x86_64_hosted.bin");
static X86_64_LIBRARY: &[u8] = include_bytes!("start/x86_64_library.bin");
static X86_64_FREEBSD: &[u8] = include_bytes!("start/x86_64_freebsd.bin");
static X86_64_FREEBSD_HOSTED: &[u8] = include_bytes!("start/x86_64_freebsd_hosted.bin");
static X86_64_FREEBSD_LIBRARY: &[u8] = include_bytes!("start/x86_64_freebsd_library.bin");
static X86_64_WINDOWS: &[u8] = include_bytes!("start/x86_64_windows.bin");
static X86_64_WINDOWS_LIBRARY: &[u8] = include_bytes!("start/x86_64_windows_library.bin");
static X86_64_BARE: &[u8] = include_bytes!("start/x86_64_bare.bin");
static AARCH64_BARE: &[u8] = include_bytes!("start/aarch64_bare.bin");
static X86_64_ANDROID_HOSTED: &[u8] = include_bytes!("start/x86_64_android_hosted.bin");
static X86_64_ANDROID_LIBRARY: &[u8] = include_bytes!("start/x86_64_android_library.bin");
static AARCH64: &[u8] = include_bytes!("start/aarch64.bin");
static AARCH64_HOSTED: &[u8] = include_bytes!("start/aarch64_hosted.bin");
static AARCH64_LIBRARY: &[u8] = include_bytes!("start/aarch64_library.bin");
static AARCH64_LINUX_HOSTED: &[u8] = include_bytes!("start/aarch64_linux_hosted.bin");
static AARCH64_LINUX_LIBRARY: &[u8] = include_bytes!("start/aarch64_linux_library.bin");
static AARCH64_ANDROID_HOSTED: &[u8] = include_bytes!("start/aarch64_android_hosted.bin");
static AARCH64_ANDROID_LIBRARY: &[u8] = include_bytes!("start/aarch64_android_library.bin");
static RISCV64: &[u8] = include_bytes!("start/riscv64.bin");
static RISCV64_HOSTED: &[u8] = include_bytes!("start/riscv64_hosted.bin");
static RISCV64_LIBRARY: &[u8] = include_bytes!("start/riscv64_library.bin");
static AARCH64_FREEBSD: &[u8] = include_bytes!("start/aarch64_freebsd.bin");
static AARCH64_FREEBSD_HOSTED: &[u8] = include_bytes!("start/aarch64_freebsd_hosted.bin");
static AARCH64_FREEBSD_LIBRARY: &[u8] = include_bytes!("start/aarch64_freebsd_library.bin");

static REBASE_ON_X86_64: &[u8] = include_bytes!("start/x86_64_rebase.bin");
static REBASE_ON_AARCH64: &[u8] = include_bytes!("start/aarch64_rebase.bin");
static REBASE_ON_RISCV64: &[u8] = include_bytes!("start/riscv64_rebase.bin");
static REBASE_HOSTED_ON_X86_64: &[u8] = include_bytes!("start/x86_64_rebase_hosted.bin");
static REBASE_HOSTED_ON_AARCH64: &[u8] = include_bytes!("start/aarch64_rebase_hosted.bin");
static REBASE_HOSTED_ON_RISCV64: &[u8] = include_bytes!("start/riscv64_rebase_hosted.bin");

const SCRATCH_SIZE: u64 = 64 << 30;
const SCRATCH_SIZE_ON_MACOS: u64 = 16 << 30;
const SCRATCH_SIZE_ON_IOS: u64 = 256 << 20;
const SMALLEST_SCRATCH: u64 = 1 << 28;
const SCRATCH_SIZE_ON_RISCV: u64 = 16 << 30;
pub const THREAD_BLOCK_SIZE: u64 = dream_ir::THREAD_BLOCK_WORDS as u64 * 8;
pub const FIRST_OUTPUT_SIZE: u64 = 1024;
pub const SIGNAL_STACK_SIZE: u64 = 0x10000;
const IMPORTS_ON_WINDOWS: [&str; 7] = ["VirtualAlloc", "VirtualQuery", "AddVectoredExceptionHandler", "SetThreadStackGuarantee", "GetStdHandle", "WriteFile", "TerminateProcess"];
const IMPORTS_OF_LIBRARIES_ON_WINDOWS: [&str; 8] = ["VirtualAlloc", "VirtualQuery", "AddVectoredExceptionHandler", "RemoveVectoredExceptionHandler", "GetStdHandle", "WriteFile", "TerminateProcess", "FlsFree"];
pub const IMPORTS: [&str; 7] = ["mmap", "mprotect", "getrlimit", "sigaltstack", "sigaction", "write", "_exit"];
const IMPORTS_BESIDE_C: [&str; 11] = ["mmap", "mprotect", "getrlimit", "sigaltstack", "sigaction", "write", "_exit", "pthread_key_create", "pthread_setspecific", "pthread_key_delete", "abort"];
pub const SIZE_OF_THREAD_PLACE: u64 = 16;
const OF_LINUX: [&str; 1] = ["__libc_start_main"];
const OF_FREEBSD: [&str; 1] = ["__libc_start1"];
const OF_ANDROID: [&str; 1] = ["__libc_init"];
const OF_LIBRARIES_ON_ANDROID: [&str; 4] = ["android_set_abort_message", "pthread_key_create", "pthread_setspecific", "pthread_getspecific"];
pub const SLOT_ALWAYS_EMPTY: u64 = 48;

const X86_64_PARAMS: usize = 64;
const X86_64_LIBRARY_PARAMS: usize = 24;
const X86_64_LIBRARY_PARAMS_ON_ANDROID: usize = 40;
const X86_64_WINDOWS_PARAMS: usize = 32;
const RESCUE_ON_WINDOWS: std::ops::Range<usize> = 777..978;
const _: () = assert!(X86_64_WINDOWS_LIBRARY[RESCUE_ON_WINDOWS.start] == 0x53 && X86_64_WINDOWS_LIBRARY[RESCUE_ON_WINDOWS.end - 1] == 0xc3);
const WORDS_OF_LIBRARY_ON_WINDOWS: u64 = 2240 + 8 * 8160;
const PLACE_OF_WORDS_ON_WINDOWS: u64 = 64;
const _: () = assert!(PLACE_OF_WORDS_ON_WINDOWS + WORDS_OF_LIBRARY_ON_WINDOWS <= THREAD_BLOCK_SIZE + SIGNAL_STACK_SIZE);
const EXPLAINS: usize = 0x798;
const EXPLAINS_ON_FREEBSD: usize = 0x808;
const _: () = assert!(begins_to_explain(X86_64, EXPLAINS) && begins_to_explain(X86_64_FREEBSD, EXPLAINS_ON_FREEBSD));
const ROOM_FOR_NEEDS: usize = 96;

const fn begins_to_explain(code: &[u8], at: usize) -> bool {
    code[at] == 0x49 && code[at + 1] == 0x89 && code[at + 2] == 0xe4 && code[at + 3] == 0x49 && code[at + 4] == 0x89 && code[at + 5] == 0xdf
}
const FIXED_PARAMS: usize = 40 + ROOM_FOR_NEEDS;
const THREAD_SLOT_PARAM: usize = 8;
const SAVED_REGISTERS: u8 = 6;
const YMM_SAVED: u8 = 2;
const ZMM_SAVED: u8 = 7;
const END: u8 = 255;

pub const SYSTEM_ON_ARM: u64 = 836;
pub const LEAVE_ON_ARM: u64 = 1392;
pub const CALL_WRITE_ON_ARM: u64 = 5;

pub const ATTACH_IN_HOSTED: u64 = 0x30a;
pub const ATTACH_IN_HOSTED_ON_FREEBSD: u64 = 0x33d;
pub const SLOTS_IN_LIBRARY_ON_FREEBSD: [u64; 3] = [0x16e, 0x208, 0x3f7];
pub const ATTACH_IN_HOSTED_ON_ARM: u64 = 500;
pub const ATTACH_IN_HOSTED_ON_ARM_LINUX: u64 = 0x284;
pub const SLOTS_IN_LIBRARY: [u64; 3] = [0x164, 0x1fe, 0x3db];
pub const SLOTS_IN_HOSTED_ON_ARM_LINUX: [u64; 2] = [0x2fc, 0x4ac];
pub const SLOTS_IN_LIBRARY_ON_ARM_LINUX: [u64; 2] = [256, 700];
pub const ATTACH_IN_HOSTED_ON_ANDROID: u64 = 0x308;
pub const ATTACH_IN_HOSTED_ON_ARM_ANDROID: u64 = 0x278;
pub const LOADED_ON_ANDROID: u64 = 0x4b1;
pub const SLOTS_IN_HOSTED_ON_ARM_ANDROID: [u64; 2] = [0x2f0, 0x4a0];
pub const ATTACH_IN_HOSTED_ON_ARM_FREEBSD: u64 = 0x264;
pub const SLOTS_IN_HOSTED_ON_ARM_FREEBSD: [u64; 2] = [0x2dc, 0x4c0];
pub const SLOTS_IN_LIBRARY_ON_ARM_FREEBSD: [u64; 2] = [256, 752];

pub const ATTACH_IN_HOSTED_ON_RISCV: u64 = 470;
pub const SLOTS_IN_HOSTED_ON_RISCV: [u64; 2] = [566, 1188];
pub const SLOTS_IN_LIBRARY_ON_RISCV: [u64; 2] = [240, 888];

pub fn thread_block_size(target: Target) -> u64 {
    match target {
        Target::X64_LINUX | Target::X64_FREEBSD => THREAD_BLOCK_SIZE + FIRST_OUTPUT_SIZE,
        _ => THREAD_BLOCK_SIZE,
    }
}

pub fn attach(target: Target) -> u64 {
    match (target.form, target.arch) {
        (Form::Hosted, Arch::X64) if target.os == Os::Android => ATTACH_IN_HOSTED_ON_ANDROID,
        (Form::Hosted, Arch::A64) if target.os == Os::Android => ATTACH_IN_HOSTED_ON_ARM_ANDROID,
        (Form::Hosted, Arch::X64) if target.os == Os::FreeBsd => ATTACH_IN_HOSTED_ON_FREEBSD,
        (Form::Hosted, Arch::X64) => ATTACH_IN_HOSTED,
        (Form::Hosted, Arch::A64) if target.os == Os::Linux => ATTACH_IN_HOSTED_ON_ARM_LINUX,
        (Form::Hosted, Arch::A64) if target.os == Os::FreeBsd => ATTACH_IN_HOSTED_ON_ARM_FREEBSD,
        (Form::Hosted, Arch::A64) => ATTACH_IN_HOSTED_ON_ARM,
        (Form::Hosted, Arch::Rv64) => ATTACH_IN_HOSTED_ON_RISCV,
        _ => 0,
    }
}

pub fn runs_when_loaded(target: Target) -> Option<u64> {
    (target.with(Form::Static) == Target::X64_ANDROID && target.form == Form::Library).then_some(LOADED_ON_ANDROID)
}

pub fn first_imports(target: Target) -> &'static [&'static str] {
    match (target.os, target.form) {
        (Os::Android, Form::Hosted) => &OF_ANDROID,
        (Os::Android, Form::Library) if target.asks_for_thread() => &OF_LIBRARIES_ON_ANDROID[..1],
        (Os::Android, Form::Library) => &OF_LIBRARIES_ON_ANDROID,
        (Os::FreeBsd, Form::Hosted) => &OF_FREEBSD,
        (_, Form::Hosted) => &OF_LINUX,
        _ => &[],
    }
}

pub fn thread_slots_in_library(target: Target) -> [u64; 3] {
    if target.os == Os::FreeBsd { SLOTS_IN_LIBRARY_ON_FREEBSD } else { SLOTS_IN_LIBRARY }
}

pub fn thread_slots(target: Target) -> &'static [u64] {
    match (target.os, target.form) {
        (_, Form::Hosted) if target.arch == Arch::Rv64 => &SLOTS_IN_HOSTED_ON_RISCV,
        (_, Form::Library) if target.arch == Arch::Rv64 => &SLOTS_IN_LIBRARY_ON_RISCV,
        (Os::Linux, Form::Hosted) => &SLOTS_IN_HOSTED_ON_ARM_LINUX,
        (Os::Android, Form::Hosted) => &SLOTS_IN_HOSTED_ON_ARM_ANDROID,
        (Os::Linux, Form::Library) => &SLOTS_IN_LIBRARY_ON_ARM_LINUX,
        (Os::FreeBsd, Form::Hosted) => &SLOTS_IN_HOSTED_ON_ARM_FREEBSD,
        (Os::FreeBsd, Form::Library) => &SLOTS_IN_LIBRARY_ON_ARM_FREEBSD,
        _ => &[],
    }
}

pub fn params_of_library(arch: Arch) -> usize {
    FIXED_PARAMS + if arch == Arch::A64 { THREAD_SLOT_PARAM } else { 0 }
}

const PLACE_OF_TRAPS: usize = 8;
pub fn place_of_traps(target: Target) -> u64 {
    if target.form != Form::Library {
        return 0;
    }
    let params = match target.arch {
        Arch::X64 if target.os == Os::Android => X86_64_LIBRARY_PARAMS_ON_ANDROID,
        Arch::X64 if target.os == Os::Windows => X86_64_WINDOWS_PARAMS,
        Arch::X64 => X86_64_LIBRARY_PARAMS,
        arch => params_of_library(arch),
    };
    (code(target).len() - params - PLACE_OF_TRAPS) as u64
}

pub fn imports(target: Target) -> &'static [&'static str] {
    if target.form == Form::Static { &IMPORTS } else { &IMPORTS_BESIDE_C }
}
pub fn imports_on_windows(target: Target) -> &'static [&'static str] {
    if target.form == Form::Library { &IMPORTS_OF_LIBRARIES_ON_WINDOWS } else { &IMPORTS_ON_WINDOWS }
}
pub fn rescue_on_windows() -> (u32, &'static [u8]) {
    (RESCUE_ON_WINDOWS.start as u32, &X86_64_WINDOWS_LIBRARY[RESCUE_ON_WINDOWS])
}
pub fn slot_in_data(target: Target) -> u64 {
    match target.form {
        Form::Library if runs_when_loaded(target).is_some() => 16,
        Form::Hosted | Form::Library if target.os.is_apple() => 8,
        _ => 0,
    }
}

pub struct Places {
    pub text: u64,
    pub text_size: u64,
    pub thread_block: u64,
    pub entry: u64,
    pub trap_table: u64,
    pub file_names: u64,
    pub imports: u64,
    pub thread_slot: u64,
    pub global_pointer: u64,
    pub makes_texts: bool,
}

pub fn code(target: Target) -> &'static [u8] {
    match target.arch {
        Arch::X64 if target.is_bare() => X86_64_BARE,
        Arch::A64 if target.is_bare() => AARCH64_BARE,
        Arch::X64 if target.os == Os::Windows => if target.form == Form::Library { X86_64_WINDOWS_LIBRARY } else { X86_64_WINDOWS },
        Arch::X64 if target.os == Os::Android => [&[], X86_64_ANDROID_HOSTED, X86_64_ANDROID_LIBRARY][target.form as usize],
        Arch::A64 if target.os == Os::Android => [&[], AARCH64_ANDROID_HOSTED, AARCH64_ANDROID_LIBRARY][target.form as usize],
        Arch::X64 if target.os == Os::FreeBsd => [X86_64_FREEBSD, X86_64_FREEBSD_HOSTED, X86_64_FREEBSD_LIBRARY][target.form as usize],
        Arch::X64 => [X86_64, X86_64_HOSTED, X86_64_LIBRARY][target.form as usize],
        Arch::A64 if target.os == Os::Linux => [AARCH64, AARCH64_LINUX_HOSTED, AARCH64_LINUX_LIBRARY][target.form as usize],
        Arch::A64 if target.os == Os::FreeBsd => [AARCH64_FREEBSD, AARCH64_FREEBSD_HOSTED, AARCH64_FREEBSD_LIBRARY][target.form as usize],
        Arch::A64 => [AARCH64, AARCH64_HOSTED, AARCH64_LIBRARY][target.form as usize],
        Arch::Rv64 => [RISCV64, RISCV64_HOSTED, RISCV64_LIBRARY][target.form as usize],
        Arch::Wasm32 => &[],
    }
}

fn needs_more(options: &Options) -> bool {
    options.needs.minus(Features::V3) != Features::NONE
}

fn end_of_params(target: Target) -> usize {
    match (target.arch, target.os, target.form) {
        (Arch::X64, Os::Linux, Form::Static) => EXPLAINS,
        (Arch::X64, Os::FreeBsd, Form::Static) => EXPLAINS_ON_FREEBSD,
        _ => code(target).len(),
    }
}

pub fn size(target: Target, options: &Options) -> usize {
    let whole = code(target).len();
    match target.arch {
        Arch::X64 if end_of_params(target) < whole && !needs_more(options) => end_of_params(target),
        Arch::X64 => whole + needs(target.arch, options).len(),
        Arch::A64 | Arch::Rv64 if target.form == Form::Static && !target.is_bare() => whole - ROOM_FOR_NEEDS + needs(target.arch, options).len(),
        Arch::A64 | Arch::Rv64 | Arch::Wasm32 => whole,
    }
}

pub fn params_of_x86_library(target: Target) -> usize {
    code(target).len() - X86_64_LIBRARY_PARAMS
}

pub struct Rebase {
    pub code: u64,
    pub words: u64,
    pub words_end: u64,
    pub single_end: u64,
    pub fixed: u64,
    pub fixed_size: u64,
    pub start: u64,
}

pub fn rebase(target: Target) -> &'static [u8] {
    match (target.arch, target.form) {
        (Arch::X64, Form::Static) => REBASE_ON_X86_64,
        (Arch::A64, Form::Static) => REBASE_ON_AARCH64,
        (Arch::Rv64, Form::Static) => REBASE_ON_RISCV64,
        (Arch::X64, _) => REBASE_HOSTED_ON_X86_64,
        (Arch::A64, _) => REBASE_HOSTED_ON_AARCH64,
        (Arch::Rv64, _) => REBASE_HOSTED_ON_RISCV64,
        (Arch::Wasm32, _) => &[],
    }
}

pub fn put_rebase(target: Target, r: &Rebase, out: &mut [u8]) {
    let params = [r.code, r.words, r.words_end, r.single_end, r.fixed, r.fixed_size, r.start].map(|v| (v as u32).to_le_bytes()).concat();
    out.copy_from_slice(rebase(target));
    let at = out.len() - params.len();
    out[at..].copy_from_slice(&params);
}

pub const LAYOUT_IN_BARE: u64 = 0x2c8;
pub const LAYOUT_IN_BARE_ON_ARM: u64 = 0x1d8;
pub const LAYOUT_SIZE: usize = 200;
const SEGMENTS_SIZE: usize = 24;
const PLACE_OF_LAYOUT: usize = 1;
const USUAL_REGISTERS: u64 = 7;
const WIDE_REGISTERS: u64 = 0xe0;

pub fn registers_of(options: &Options) -> u64 {
    USUAL_REGISTERS | if options.needs.has(Feature::Avx512f) { WIDE_REGISTERS } else { 0 }
}

pub fn put_bare(target: Target, text: u64, layout: &[u8], options: &Options, out: &mut [u8]) {
    let code = code(target);
    out[..code.len()].copy_from_slice(code);
    assert_eq!(layout.len(), LAYOUT_SIZE);
    if target.arch == Arch::A64 {
        return out[LAYOUT_IN_BARE_ON_ARM as usize..][..LAYOUT_SIZE].copy_from_slice(layout);
    }
    out[LAYOUT_IN_BARE as usize..][..LAYOUT_SIZE].copy_from_slice(layout);
    out[PLACE_OF_LAYOUT..][..4].copy_from_slice(&((text + LAYOUT_IN_BARE) as u32).to_le_bytes());
    assert_eq!(code.len(), LAYOUT_IN_BARE as usize + LAYOUT_SIZE + SEGMENTS_SIZE);
    out[code.len()..].copy_from_slice(&needs(target.arch, options));
}

pub fn put(target: Target, p: &Places, options: &Options, out: &mut [u8]) {
    let code = code(target);
    let kept = out.len().min(code.len());
    out[..kept].copy_from_slice(&code[..kept]);
    if target.arch == Arch::X64 && out.len() > code.len() {
        out[code.len()..].copy_from_slice(&needs(target.arch, options));
    }
    let end_of_params = if target.arch == Arch::X64 { end_of_params(target) } else { out.len() };
    let signal_stack = p.thread_block + THREAD_BLOCK_SIZE;
    let params = match target.arch {
        Arch::X64 if target.os == Os::Windows => {
            let mut params = SCRATCH_SIZE.to_le_bytes().to_vec();
            params.extend((p.text_size as u32).to_le_bytes());
            params.extend([p.entry, p.trap_table, p.file_names, p.imports, p.thread_block].map(|v| (v.wrapping_sub(p.text) as i32).to_le_bytes()).concat());
            assert_eq!(params.len(), X86_64_WINDOWS_PARAMS);
            params
        }
        Arch::X64 if target.os == Os::Android && target.form == Form::Library => {
            let params = [p.thread_block, p.trap_table, p.file_names, p.imports, p.thread_slot].map(|v| v.wrapping_sub(p.text).to_le_bytes()).concat();
            assert_eq!(params.len(), X86_64_LIBRARY_PARAMS_ON_ANDROID);
            params
        }
        Arch::X64 if target.form == Form::Library => {
            for at in thread_slots_in_library(target) {
                let distance = p.thread_slot.wrapping_sub(p.text + at) as i32;
                out[at as usize - 4..][..4].copy_from_slice(&distance.to_le_bytes());
            }
            let params = [p.thread_block, p.trap_table, p.file_names].map(|v| v.wrapping_sub(p.text).to_le_bytes()).concat();
            assert_eq!(params.len(), X86_64_LIBRARY_PARAMS);
            params
        }
        Arch::X64 => {
            let from_text = |v: u64| v.wrapping_sub(p.text);
            let is_static = target.form == Form::Static;
            let scratch = if p.makes_texts || !is_static { SCRATCH_SIZE } else { 0 };
            let imports = if is_static { needs_more(options) as u64 } else { from_text(p.imports) };
            let params = [scratch, from_text(p.thread_block), from_text(p.trap_table), from_text(p.file_names), imports, from_text(signal_stack), from_text(p.entry), p.text & u32::MAX as u64 | p.text_size << 32].map(u64::to_le_bytes).concat();
            assert_eq!(params.len(), X86_64_PARAMS);
            params
        }
        Arch::A64 | Arch::Rv64 => {
            for at in thread_slots(target) {
                let fits = put_address(target.arch, &mut out[*at as usize..][..8], p.text + at, p.thread_slot);
                assert!(fits, "the place of the thread is near the code");
            }
            let from_text = |v: u64| v.wrapping_sub(p.text) as i32;
            let first = match target.arch {
                Arch::Rv64 if p.global_pointer == 0 => 0,
                Arch::Rv64 => from_text(p.global_pointer),
                _ => target.os.is_apple() as i32,
            };
            let words = [first, from_text(p.thread_block), from_text(signal_stack), from_text(p.entry), p.text_size as i32, from_text(p.trap_table), from_text(p.file_names), from_text(p.imports)];
            let mut params = words.map(i32::to_le_bytes).concat();
            let scratch = match target.arch {
                Arch::Rv64 => SCRATCH_SIZE_ON_RISCV,
                _ if target.os.is_ios() => SCRATCH_SIZE_ON_IOS,
                _ if target.os.is_apple() => SCRATCH_SIZE_ON_MACOS,
                _ => SCRATCH_SIZE,
            };
            let place = if target.os.is_apple() { 0 } else { p.text };
            assert!(place < SMALLEST_SCRATCH && scratch % SMALLEST_SCRATCH == 0);
            params.extend((scratch | place).to_le_bytes());
            params.extend(needs(target.arch, options));
            assert!(params.len() <= FIXED_PARAMS);
            if target.form != Form::Static {
                params.resize(FIXED_PARAMS, 0);
            }
            if target.form != Form::Static && target.arch == Arch::A64 {
                params.extend((from_text(p.thread_slot) as i64).to_le_bytes());
                assert_eq!(params.len(), FIXED_PARAMS + THREAD_SLOT_PARAM);
            }
            params
        }
        Arch::Wasm32 => vec![],
    };
    out[end_of_params - params.len()..end_of_params].copy_from_slice(&params);
}

pub fn put_address(arch: Arch, pair: &mut [u8], at: u64, place: u64) -> bool {
    if arch == Arch::Rv64 {
        return RelocKind::FarPair.apply(pair, at, place as i64);
    }
    RelocKind::Page21.apply(pair, at, place as i64) && RelocKind::Low12.apply(&mut pair[4..], at + 4, place as i64)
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
            Arch::X64 => assert!(!matches!(leaf, Leaf::Extended1 | Leaf::Arm | Leaf::Riscv | Leaf::Wasm), "the start-up code does not read this leaf"),
            Arch::A64 if leaf != Leaf::Arm => continue,
            Arch::Rv64 if leaf != Leaf::Riscv => continue,
            Arch::A64 | Arch::Rv64 | Arch::Wasm32 => {}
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

#[cfg(all(test, not(windows), any(target_arch = "x86_64", target_arch = "aarch64", target_arch = "riscv64")))]
mod tests {
    use super::*;

    #[cfg(all(target_arch = "x86_64", target_os = "freebsd"))]
    std::arch::global_asm!(concat!(".set FORM, 0\n.set BSD, 1\n", include_str!("start/x86_64_common.s"), include_str!("start/x86_64.s")), options(raw));
    #[cfg(all(target_arch = "x86_64", not(target_os = "freebsd")))]
    std::arch::global_asm!(concat!(".set FORM, 0\n", include_str!("start/x86_64_common.s"), include_str!("start/x86_64.s")), options(raw));
    #[cfg(target_arch = "aarch64")]
    std::arch::global_asm!(concat!(".set FORM, 0\n", include_str!("start/aarch64.s")), options(raw));

    #[cfg(target_arch = "riscv64")]
    std::arch::global_asm!(concat!(".set FORM, 0\n", include_str!("start/riscv64.s")), options(raw));

    #[cfg(target_arch = "riscv64")]
    fn assembled() -> (&'static [u8], usize) {
        unsafe extern "C" {
            static dream_start_begin: u8;
            static dream_start_sizes: [u32; 2];
        }
        let [size, params] = unsafe { dream_start_sizes }.map(|n| n as usize);
        (unsafe { std::slice::from_raw_parts(&raw const dream_start_begin, size) }, params)
    }

    #[cfg(target_arch = "x86_64")]
    fn assembled() -> (&'static [u8], usize) {
        unsafe extern "C" {
            static dream_start_begin: u8;
            static dream_start_params: u8;
            static dream_start_explains: u8;
            static dream_start_end: u8;
        }
        let [begin, params, explains, end] = [&raw const dream_start_begin, &raw const dream_start_params, &raw const dream_start_explains, &raw const dream_start_end];
        assert_eq!(explains as usize - begin as usize, end_of_params(Target::host()));
        (unsafe { std::slice::from_raw_parts(begin, end as usize - begin as usize) }, explains as usize - params as usize)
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
        assert!(assembled == code(Target::host()), "assemble the source in src/start again and replace the .bin beside it");
        assert_eq!(params, if arch == Arch::X64 { X86_64_PARAMS } else { FIXED_PARAMS });
    }
}
