#![cfg(all(target_arch = "x86_64", any(target_os = "linux", target_os = "freebsd")))]

std::arch::global_asm!(concat!(".set FORM, 0\n.set BSD, 1\n", include_str!("../src/start/x86_64_common.s"), include_str!("../src/start/x86_64.s")), options(raw));

unsafe extern "C" {
    static dream_start_begin: u8;
    static dream_start_end: u8;
}

#[test]
fn the_start_up_code_of_programs_for_freebsd_is_what_its_source_says() {
    let [begin, end] = [&raw const dream_start_begin, &raw const dream_start_end];
    let assembled = unsafe { std::slice::from_raw_parts(begin, end as usize - begin as usize) };
    assert!(assembled == include_bytes!("../src/start/x86_64_freebsd.bin"), "assemble the source in src/start again and replace the .bin beside it");
}
