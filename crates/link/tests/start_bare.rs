#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

std::arch::global_asm!(concat!(include_str!("../src/start/x86_64_common.s"), include_str!("../src/start/x86_64_bare.s")), options(raw));

unsafe extern "C" {
    static dream_bare_begin: u8;
    static dream_bare_params: u8;
    static dream_bare_end: u8;
}

#[test]
fn the_start_up_code_without_a_system_is_what_its_source_says() {
    let begin = &raw const dream_bare_begin;
    let from_begin = |at: *const u8| at as u64 - begin as u64;
    let assembled = unsafe { std::slice::from_raw_parts(begin, from_begin(&raw const dream_bare_end) as usize) };
    assert!(assembled == include_bytes!("../src/start/x86_64_bare.bin"), "assemble the source in src/start again and replace the .bin beside it");
    assert_eq!(from_begin(&raw const dream_bare_params), dream_link::LAYOUT_IN_BARE);
}
