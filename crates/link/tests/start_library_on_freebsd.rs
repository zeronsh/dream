#![cfg(all(target_arch = "x86_64", any(target_os = "linux", target_os = "freebsd")))]

std::arch::global_asm!(concat!(".set FORM, 2\n.set BSD, 1\n", include_str!("../src/start/x86_64_common.s"), include_str!("../src/start/x86_64.s")), options(raw));

unsafe extern "C" {
    static dream_start_begin: u8;
    static dream_start_params: u8;
    static dream_start_end: u8;
    static dream_start_slot: u8;
    static dream_start_other_slot: u8;
    static dream_start_last_slot: u8;
}

#[test]
fn the_start_up_code_of_libraries_for_freebsd_is_what_its_source_says() {
    let begin = &raw const dream_start_begin;
    let from_begin = |at: *const u8| at as u64 - begin as u64;
    let assembled = unsafe { std::slice::from_raw_parts(begin, from_begin(&raw const dream_start_end) as usize) };
    assert!(assembled == include_bytes!("../src/start/x86_64_freebsd_library.bin"), "assemble the source in src/start again and replace the .bin beside it");
    assert_eq!(from_begin(&raw const dream_start_end) - from_begin(&raw const dream_start_params), 24 + 384);
    let slots = [&raw const dream_start_slot, &raw const dream_start_other_slot, &raw const dream_start_last_slot];
    assert_eq!(slots.map(from_begin), dream_link::SLOTS_IN_LIBRARY_ON_FREEBSD);
}
