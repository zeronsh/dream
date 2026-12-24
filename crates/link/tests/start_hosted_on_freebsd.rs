#![cfg(all(target_arch = "x86_64", any(target_os = "linux", target_os = "freebsd")))]

std::arch::global_asm!(concat!(".set FORM, 1\n.set BSD, 1\n", include_str!("../src/start/x86_64_common.s"), include_str!("../src/start/x86_64.s")), options(raw));

unsafe extern "C" {
    static dream_start_begin: u8;
    static dream_start_params: u8;
    static dream_start_end: u8;
    static dream_start_attach: u8;
}

#[test]
fn the_start_up_code_of_programs_beside_a_c_library_for_freebsd_is_what_its_source_says() {
    let begin = &raw const dream_start_begin;
    let from_begin = |at: *const u8| at as u64 - begin as u64;
    let assembled = unsafe { std::slice::from_raw_parts(begin, from_begin(&raw const dream_start_end) as usize) };
    assert!(assembled == include_bytes!("../src/start/x86_64_freebsd_hosted.bin"), "assemble the source in src/start again and replace the .bin beside it");
    assert_eq!(from_begin(&raw const dream_start_end) - from_begin(&raw const dream_start_params), 32 + 384 + 8);
    assert_eq!(from_begin(&raw const dream_start_attach), dream_link::ATTACH_IN_HOSTED_ON_FREEBSD);
}
