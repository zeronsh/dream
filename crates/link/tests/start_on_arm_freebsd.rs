#![cfg(all(target_arch = "aarch64", any(target_os = "linux", target_os = "freebsd")))]

std::arch::global_asm!(concat!(".set BSD, 1\n.set FORM, 0\n", include_str!("../src/start/aarch64.s")), options(raw));

unsafe extern "C" {
    static dream_start_begin: u8;
    static dream_start_sizes: [u32; 2];
}

#[test]
fn the_start_up_code_of_programs_for_freebsd_on_arm_is_what_its_source_says() {
    let [size, params] = unsafe { dream_start_sizes };
    let assembled = unsafe { std::slice::from_raw_parts(&raw const dream_start_begin, size as usize) };
    assert!(assembled == include_bytes!("../src/start/aarch64_freebsd.bin"), "assemble the source in src/start again and replace the .bin beside it");
    assert_eq!(params, 40 + 96);
}
