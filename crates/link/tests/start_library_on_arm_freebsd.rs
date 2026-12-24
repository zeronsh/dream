#![cfg(all(target_arch = "aarch64", any(target_os = "linux", target_os = "freebsd")))]

std::arch::global_asm!(concat!(".set LINUX, 1\n.set BSD, 1\n.set FORM, 2\n", include_str!("../src/start/aarch64.s")), options(raw));

unsafe extern "C" {
    static dream_start_begin: u8;
    static dream_start_sizes: [u32; 7];
}

#[test]
fn the_start_up_code_of_libraries_on_arm_freebsd_is_what_its_source_says() {
    let [size, params, _, _, attach, slots @ ..] = unsafe { dream_start_sizes };
    let assembled = unsafe { std::slice::from_raw_parts(&raw const dream_start_begin, size as usize) };
    assert!(assembled == include_bytes!("../src/start/aarch64_freebsd_library.bin"), "assemble the source in src/start again and replace the .bin beside it");
    assert_eq!(params, 40 + 96 + 8);
    let first = u32::from_le_bytes(assembled[..4].try_into().unwrap());
    assert_eq!(first, 0x1400_0000 | attach / 4);
    assert_eq!(slots.map(u64::from), dream_link::SLOTS_IN_LIBRARY_ON_ARM_FREEBSD);
}
