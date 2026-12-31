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
static X86_64_WINDOWS_ARCHIVE: &[u8] = include_bytes!("start/x86_64_windows_archive.bin");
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

const SCRATCH_SIZE: u64 = 64 << 30;
const SCRATCH_SIZE_ON_MACOS: u64 = 16 << 30;
const SCRATCH_SIZE_ON_IOS: u64 = 256 << 20;
const SCRATCH_SIZE_ON_RISCV: u64 = 16 << 30;
pub const THREAD_BLOCK_SIZE: u64 = dream_ir::THREAD_BLOCK_WORDS as u64 * 8;
pub const FIRST_OUTPUT_SIZE: u64 = 1024;
pub const SIGNAL_STACK_SIZE: u64 = 0x10000;
const IMPORTS_ON_WINDOWS: [&str; 7] = ["VirtualAlloc", "VirtualQuery", "AddVectoredExceptionHandler", "SetThreadStackGuarantee", "GetStdHandle", "WriteFile", "TerminateProcess"];
const IMPORTS_OF_LIBRARIES_ON_WINDOWS: [&str; 9] = ["VirtualAlloc", "VirtualQuery", "AddVectoredExceptionHandler", "RemoveVectoredExceptionHandler", "GetStdHandle", "WriteFile", "TerminateProcess", "FlsFree", "VirtualFree"];
pub const IMPORTS: [&str; 7] = ["mmap", "mprotect", "getrlimit", "sigaltstack", "sigaction", "write", "_exit"];
const IMPORTS_BESIDE_C: [&str; 11] = ["mmap", "mprotect", "getrlimit", "sigaltstack", "sigaction", "write", "_exit", "pthread_key_create", "pthread_setspecific", "pthread_key_delete", "abort"];
pub const SIZE_OF_THREAD_PLACE: u64 = 16;
const OF_LINUX: [&str; 1] = ["__libc_start_main"];
const OF_FREEBSD: [&str; 1] = ["__libc_start1"];
const OF_ANDROID: [&str; 1] = ["__libc_init"];
const OF_LIBRARIES_ON_ANDROID: [&str; 4] = ["android_set_abort_message", "pthread_key_create", "pthread_setspecific", "pthread_getspecific"];
pub const SLOT_ALWAYS_EMPTY: u64 = 48;

const X86_64_PARAMS: usize = 40;
const X86_64_LIBRARY_PARAMS: usize = 24;
const X86_64_ANDROID_PARAMS: [usize; 3] = [0, 56, 40];
const X86_64_WINDOWS_PARAMS: usize = 32;
const X86_64_WINDOWS_ARCHIVE_PARAMS: usize = 44;
const RESCUE_IN_ARCHIVE_ON_WINDOWS: std::ops::Range<usize> = 927..1128;
const RESCUE_ON_WINDOWS: std::ops::Range<usize> = 838..1039;
pub const CALLED_IN_ARCHIVE_ON_WINDOWS: [usize; 5] = [0, 782, 907, RESCUE_IN_ARCHIVE_ON_WINDOWS.start, 1036];
const _: () = assert!(X86_64_WINDOWS_LIBRARY[RESCUE_ON_WINDOWS.start] == 0x53 && X86_64_WINDOWS_LIBRARY[RESCUE_ON_WINDOWS.end - 1] == 0xc3);
const _: () = assert!(X86_64_WINDOWS_ARCHIVE[RESCUE_IN_ARCHIVE_ON_WINDOWS.start] == 0x53 && X86_64_WINDOWS_ARCHIVE[RESCUE_IN_ARCHIVE_ON_WINDOWS.end - 1] == 0xc3);
const WORDS_OF_LIBRARY_ON_WINDOWS: u64 = 2240 + 8 * 8160;
const PLACE_OF_WORDS_ON_WINDOWS: u64 = 64;
const _: () = assert!(PLACE_OF_WORDS_ON_WINDOWS + WORDS_OF_LIBRARY_ON_WINDOWS <= THREAD_BLOCK_SIZE + SIGNAL_STACK_SIZE);
const EXPLAINS: usize = 0x748;
const EXPLAINS_ON_FREEBSD: usize = 0x7c0;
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

pub const SYSTEM_ON_ARM: u64 = 832;
pub const LEAVE_ON_ARM: u64 = 1396;
pub const CALL_WRITE_ON_ARM: u64 = 5;

pub const ATTACH_IN_HOSTED: u64 = 0x2ea;
pub const ATTACH_IN_HOSTED_ON_FREEBSD: u64 = 0x31d;
pub const SLOTS_IN_LIBRARY_ON_FREEBSD: [u64; 3] = [0x16e, 0x208, 0x3f7];
pub const ATTACH_IN_HOSTED_ON_ARM: u64 = 496;
pub const ATTACH_IN_HOSTED_ON_ARM_LINUX: u64 = 0x280;
pub const SLOTS_IN_LIBRARY: [u64; 3] = [0x164, 0x1fe, 0x3db];
pub const SLOTS_IN_HOSTED_ON_ARM_LINUX: [u64; 2] = [0x2f8, 0x4a8];
pub const SLOTS_IN_LIBRARY_ON_ARM_LINUX: [u64; 2] = [256, 700];
pub const ATTACH_IN_HOSTED_ON_ANDROID: u64 = 0x308;
pub const ATTACH_IN_HOSTED_ON_ARM_ANDROID: u64 = 0x274;
pub const LOADED_ON_ANDROID: u64 = 0x4b1;
pub const SLOTS_IN_HOSTED_ON_ARM_ANDROID: [u64; 2] = [0x2ec, 0x49c];
pub const ATTACH_IN_HOSTED_ON_ARM_FREEBSD: u64 = 0x260;
pub const SLOTS_IN_HOSTED_ON_ARM_FREEBSD: [u64; 2] = [0x2d8, 0x4bc];
pub const SLOTS_IN_LIBRARY_ON_ARM_FREEBSD: [u64; 2] = [256, 752];

pub const ATTACH_IN_HOSTED_ON_RISCV: u64 = 464;
pub const SLOTS_IN_HOSTED_ON_RISCV: [u64; 2] = [560, 1182];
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
        Arch::X64 if target.os == Os::Android => X86_64_ANDROID_PARAMS[target.form as usize],
        Arch::X64 if target.os == Os::Windows => params_on_windows(target),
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
pub fn rescue_on_windows(target: Target) -> (u32, &'static [u8]) {
    let place = if target.into_host { RESCUE_IN_ARCHIVE_ON_WINDOWS } else { RESCUE_ON_WINDOWS };
    (place.start as u32, &code(target)[place])
}
fn params_on_windows(target: Target) -> usize {
    if target.into_host { X86_64_WINDOWS_ARCHIVE_PARAMS } else { X86_64_WINDOWS_PARAMS }
}
pub fn needs_after_params(target: Target, options: &Options) -> usize {
    size(target, options) - code(target).len()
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
        Arch::X64 if target.os == Os::Windows && target.into_host => X86_64_WINDOWS_ARCHIVE,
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
    is_before_avx(options) || options.needs.minus(Features::V3) != Features::NONE
}

fn is_before_avx(options: &Options) -> bool {
    !options.needs.has(Feature::Avx)
}

const READS_SAVED_REGISTERS: [u8; 3] = [0x0f, 0x01, 0xd0];
const JUMPS_IF_THEY_CANNOT_BE_READ: u8 = 0x73;
const NONE_ARE_SAVED: [u8; 3] = [0x31, 0xc0, 0x90];
const CLEARS_UPPER_HALVES: [u8; 3] = [0xc5, 0xf8, 0x77];
const NOTHING: [u8; 3] = [0x0f, 0x1f, 0x00];
const PROBE: [u8; 9] = [0xb8, 1, 0, 0, 0, 0xf3, 0x0f, 0xbd, 0xc0];
const END_OF_PROBE: [u8; 3] = [0xc5, 0xfc, 0x77];

fn put_before_avx(code: &mut [u8]) {
    if let Some(at) = code.windows(PROBE.len()).position(|w| w == PROBE) {
        let len = code[at..].windows(END_OF_PROBE.len()).position(|w| w == END_OF_PROBE).expect("the probe ends") + END_OF_PROBE.len();
        code[at..at + 2].copy_from_slice(&[0xeb, len as u8 - 2]);
        code[at + 2..at + len].fill(0x90);
    }
    for at in 4..code.len() - 2 {
        let now: [u8; 3] = code[at..at + 3].try_into().unwrap();
        let then = match now {
            READS_SAVED_REGISTERS if code[at - 4] != JUMPS_IF_THEY_CANNOT_BE_READ => NONE_ARE_SAVED,
            CLEARS_UPPER_HALVES => NOTHING,
            [0xc5, upper @ (0xf8 | 0x78), moves @ (0x28 | 0x29)] => [if upper == 0xf8 { 0x40 } else { 0x44 }, 0x0f, moves],
            _ => continue,
        };
        code[at..at + 3].copy_from_slice(&then);
    }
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
    if target.arch == Arch::X64 && is_before_avx(options) {
        put_before_avx(&mut out[..kept]);
    }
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
            params.resize(params_on_windows(target), 0);
            params
        }
        Arch::X64 if target.os == Os::Android => {
            let from_text = |v: u64| v.wrapping_sub(p.text).to_le_bytes();
            let common = [p.thread_block, p.trap_table, p.file_names, p.imports];
            let params = match target.form {
                Form::Library => common.into_iter().chain([p.thread_slot]).flat_map(from_text).collect::<Vec<u8>>(),
                _ => SCRATCH_SIZE.to_le_bytes().into_iter().chain(common.into_iter().chain([signal_stack, p.entry]).flat_map(from_text)).collect(),
            };
            assert_eq!(params.len(), X86_64_ANDROID_PARAMS[target.form as usize]);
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
            let scratch = if p.makes_texts || target.form == Form::Hosted { SCRATCH_SIZE } else { 0 };
            let mut params = scratch.to_le_bytes().to_vec();
            params.extend([p.thread_block, signal_stack, p.entry, p.text, p.trap_table, p.file_names].map(|v| (v as u32).to_le_bytes()).concat());
            params.extend(if target.form == Form::Hosted { p.imports } else { needs_more(options) as u64 }.to_le_bytes());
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
            params.extend(scratch.to_le_bytes());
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
        if features.has(Feature::Avx) {
            need(SAVED_REGISTERS, YMM_SAVED, "a system that saves the AVX registers");
        }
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

    #[test]
    fn what_the_start_up_code_of_static_libraries_for_windows_gives_away_is_named() {
        let code = X86_64_WINDOWS_ARCHIVE;
        let is_load = |w: &[u8]| matches!(w[0], 0x48 | 0x4c) && w[1] == 0x8d && w[2] & 0xc7 == 5;
        let loads: Vec<usize> = code.windows(7).enumerate().filter(|(_, w)| is_load(w)).map(|(at, _)| at).collect();
        let place = |at: usize| (at + 7).wrapping_add_signed(i32::from_le_bytes(code[at + 3..at + 7].try_into().unwrap()) as isize);
        let mut in_code: Vec<usize> = loads.iter().map(|&at| place(at)).filter(|p| p < loads.last().unwrap()).collect();
        in_code.sort_unstable();
        in_code.dedup();
        assert_eq!(in_code, CALLED_IN_ARCHIVE_ON_WINDOWS);
    }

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
    fn the_start_up_code_runs_before_avx() {
        let all = [X86_64, X86_64_HOSTED, X86_64_LIBRARY, X86_64_FREEBSD, X86_64_FREEBSD_HOSTED, X86_64_FREEBSD_LIBRARY, X86_64_WINDOWS, X86_64_WINDOWS_LIBRARY, X86_64_WINDOWS_ARCHIVE, X86_64_BARE, X86_64_ANDROID_HOSTED, X86_64_ANDROID_LIBRARY];
        let has = |code: &[u8], bytes: &[u8]| code.windows(bytes.len()).filter(|w| *w == bytes).count();
        for code in all {
            let mut old = code.to_vec();
            put_before_avx(&mut old);
            let reads = |code: &[u8]| (4..code.len() - 2).filter(|at| code[*at..at + 3] == READS_SAVED_REGISTERS && code[at - 4] != JUMPS_IF_THEY_CANNOT_BE_READ).count();
            assert_eq!(reads(&old), 0);
            for newer in [&[0xf3, 0x0f, 0xbd][..], &[0xf3, 0x0f, 0xbc], &[0x0f, 0x38, 0xf0], &[0xc4, 0xe2], &[0xc4, 0xe3], &[0xc5, 0xf8], &[0xc5, 0xfc], &[0xc5, 0xfd], &[0xc5, 0x78, 0x28], &[0xc5, 0x78, 0x29]] {
                assert_eq!(has(&old, newer), 0, "{newer:02x?}");
            }
            let moved = |code: &[u8], first: [u8; 2]| (0..code.len() - 3).filter(|at| code[*at] == first[0] && (code[at + 1] == first[1]) && matches!(code[at + 2], 0x28 | 0x29)).count();
            assert_eq!(moved(&old, [0x40, 0x0f]) + moved(&old, [0x44, 0x0f]), moved(code, [0xc5, 0xf8]) + moved(code, [0xc5, 0x78]));
        }
    }

    #[test]
    fn the_start_up_code_is_what_its_source_says() {
        let (assembled, params) = assembled();
        let arch = Target::host().arch;
        assert!(assembled == code(Target::host()), "assemble the source in src/start again and replace the .bin beside it");
        assert_eq!(params, if arch == Arch::X64 { X86_64_PARAMS } else { FIXED_PARAMS });
    }
}
