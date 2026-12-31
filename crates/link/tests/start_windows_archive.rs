#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

std::arch::global_asm!(concat!(".set LIBRARY, 1\n.set ARCHIVE, 1\n", include_str!("../src/start/x86_64_common.s"), include_str!("../src/start/x86_64_windows.s")), options(raw));

unsafe extern "C" {
    static dream_windows_begin: u8;
    static dream_windows_params: u8;
    static dream_windows_end: u8;
}

#[test]
fn the_start_up_code_of_static_libraries_for_windows_is_what_its_source_says() {
    let [begin, params, end] = [&raw const dream_windows_begin, &raw const dream_windows_params, &raw const dream_windows_end];
    let assembled = unsafe { std::slice::from_raw_parts(begin, end as usize - begin as usize) };
    assert!(assembled == include_bytes!("../src/start/x86_64_windows_archive.bin"), "assemble the source in src/start again and replace the .bin beside it");
    assert_eq!(end as usize - params as usize, 44);
}
