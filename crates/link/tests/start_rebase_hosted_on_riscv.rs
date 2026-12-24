#![cfg(all(target_arch = "riscv64", target_os = "linux"))]

std::arch::global_asm!(concat!(".set HOSTED, 1\n", include_str!("../src/start/riscv64_rebase.s")), options(raw));

unsafe extern "C" {
    static dream_rebase_begin: u8;
    static dream_rebase_end: u8;
}

#[test]
fn the_code_that_adjusts_the_pointers_of_programs_beside_a_c_library_on_riscv_is_what_its_source_says() {
    let begin = &raw const dream_rebase_begin;
    let assembled = unsafe { std::slice::from_raw_parts(begin, (&raw const dream_rebase_end).offset_from_unsigned(begin)) };
    assert!(assembled == include_bytes!("../src/start/riscv64_rebase_hosted.bin"), "assemble the source in src/start again and replace the .bin beside it");
}
