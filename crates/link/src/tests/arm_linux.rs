use super::*;
use crate::start::{self, Places, THREAD_BLOCK_SIZE};
use dream_cpu::{Feature, Leaf};
use std::os::unix::process::{CommandExt, ExitStatusExt};

const PAGE: usize = 0x10000;
const HWCAP: u64 = 16;

unsafe extern "C" {
    fn mmap(at: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, offset: i64) -> *mut u8;
    fn mprotect(at: *mut u8, len: usize, prot: i32) -> i32;
}

fn arm() -> Vec<Feature> {
    Feature::ALL.iter().copied().filter(|f| f.place().0 == Leaf::Arm).collect()
}

fn exit_with_42() -> Vec<u8> {
    [0xd2800540u32, 0xd2800ba8, 0xd4000001].map(u32::to_le_bytes).concat()
}

fn starts_on(has: &[Feature], needs: &[Feature]) -> (i32, String) {
    let options = Options { compiled_for: "a test", needs: Features::of(needs), ..Options::default() };
    let memory = unsafe { mmap(std::ptr::null_mut(), 3 * PAGE, 3, 0x22, -1, 0) };
    let text = memory as u64;
    let size = start::size(Target::A64_LINUX, &options);
    let entry = size.next_multiple_of(16);
    let data = text + PAGE as u64;
    let places = Places { text, text_size: PAGE as u64, thread_block: data, entry: text + entry as u64, trap_table: data, file_names: data, imports: data, thread_slot: 0, global_pointer: 0, makes_texts: true };
    assert!(THREAD_BLOCK_SIZE < PAGE as u64);
    let bits = has.iter().fold(0u64, |all, f| all | 1 << f.place().1);
    let stack = [1, text, 0, text, text, 0, 6, PAGE as u64, HWCAP, bits, 0, 0];
    let top = data + 2 * PAGE as u64 - 0x1000;
    unsafe {
        start::put(Target::A64_LINUX, &places, &options, std::slice::from_raw_parts_mut(memory, size));
        let exit = exit_with_42();
        std::ptr::copy_nonoverlapping(exit.as_ptr(), memory.add(entry), exit.len());
        std::ptr::copy_nonoverlapping(stack.as_ptr(), top as *mut u64, stack.len());
        for line in (0..PAGE).step_by(16) {
            std::arch::asm!("dc cvau, {0}", "dsb ish", "ic ivau, {0}", "dsb ish", "isb", in(reg) memory.add(line));
        }
        assert_eq!(mprotect(memory, PAGE, 5), 0);
        let start = move || -> std::io::Result<()> { std::arch::asm!("mov sp, {0}", "br {1}", in(reg) top, in(reg) text, options(noreturn)) };
        let out = Command::new("/proc/self/exe").pre_exec(start).output().unwrap();
        (out.status.code().unwrap_or_else(|| -out.status.signal().unwrap()), String::from_utf8(out.stderr).unwrap())
    }
}

#[test]
fn a_cpu_without_what_the_program_needs_is_named_at_the_start() {
    let every = arm();
    assert_eq!(starts_on(&every, &every), (42, "".into()));
    assert_eq!(starts_on(&[], &[]), (42, "".into()));
    for f in arm() {
        let others: Vec<Feature> = arm().into_iter().filter(|o| *o != f).collect();
        assert_eq!(starts_on(&others, &others), (42, "".into()));
        let text = format!("fatal: this program was compiled for a test and needs {}, which this CPU does not have\n", f.name());
        assert_eq!(starts_on(&others, &every), (132, text));
    }
    let names: Vec<&str> = every.iter().map(|f| f.name()).collect();
    let text = format!("fatal: this program was compiled for a test and needs {}, which this CPU does not have\n", names.join(", "));
    assert_eq!(starts_on(&[], &every), (132, text));
}

#[test]
fn programs_ask_this_cpu() {
    let mut c = Case::default();
    c.function("main", &[&exit_with_42()]);
    assert_eq!(c.run(), (42, "".into(), "".into()));
    let needs = Features::of_this_machine();
    assert_eq!(c.run_with(Options { compiled_for: "a test", needs, ..Options::default() }), (42, "".into(), "".into()));
}
