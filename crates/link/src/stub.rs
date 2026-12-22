use dream_cpu::{Feature, Features, Leaf};
use std::arch::global_asm;

global_asm!(
    r#"
.section .rodata.dream_start,"a",@progbits
.balign 16
.globl dream_start_begin
.hidden dream_start_begin
dream_start_begin:
    mov r12, rsp
    sub rsp, 0x800
    mov eax, 1
    cpuid
    mov dword ptr [rsp], ecx
    xor r13d, r13d
    bt ecx, 27
    jnc .Lregisters_not_saved
    xor ecx, ecx
    xgetbv
    mov r13d, eax
.Lregisters_not_saved:
    mov dword ptr [rsp + 24], r13d
    mov dword ptr [rsp + 16], 0
    xor r8d, r8d
    xor r9d, r9d
    xor r10d, r10d
    xor eax, eax
    cpuid
    cmp eax, 7
    jb .Lno_extended_features
    mov eax, 7
    xor ecx, ecx
    cpuid
    mov r8d, ebx
    mov r9d, ecx
    mov r10d, edx
.Lno_extended_features:
    mov dword ptr [rsp + 4], r8d
    mov dword ptr [rsp + 8], r9d
    mov dword ptr [rsp + 12], r10d
    mov eax, 0x80000001
    cpuid
    mov dword ptr [rsp + 20], ecx
    lea rbx, [rip + .Lneeds]
    mov rsi, rbx
    lea rdi, [rsp + 64]
    xor ebp, ebp
.Lnext_text_of_needs:
    lodsb
    test al, al
    jnz .Lnext_text_of_needs
    movzx eax, byte ptr [rsi]
    cmp eax, 255
    je .Lneeds_checked
    movzx ecx, byte ptr [rsi + 1]
    add rsi, 2
    mov eax, dword ptr [rsp + rax * 4]
    bt eax, ecx
    jc .Lnext_text_of_needs
    push rsi
    lea rsi, [rip + .Lalso_needs]
    inc ebp
    cmp ebp, 1
    jne .Lbefore_name
    lea rsi, [rip + .Lcompiled_for]
    call .Lput_text
    mov rsi, rbx
    call .Lput_text
    lea rsi, [rip + .Land_needs]
.Lbefore_name:
    call .Lput_text
    mov rsi, qword ptr [rsp]
    call .Lput_text
    pop rsi
    jmp .Lnext_text_of_needs
.Lneeds_checked:
    test ebp, ebp
    jz .Lcpu_is_sufficient
    lea rsi, [rip + .Lmissing_here]
    call .Lput_text
    lea rsi, [rsp + 64]
    mov rdx, rdi
    sub rdx, rsi
    mov edi, 2
    mov eax, 1
    syscall
    mov edi, 132
    mov eax, 231
    syscall
    ud2
.Lcpu_is_sufficient:
    mov rsp, r12
    mov rbx, rsp

    mov ebp, dword ptr [rip + .Lthread_block]
    mov qword ptr [rbp], rbp
    mov rsi, rbp
    mov edi, 0x1002
    mov eax, 158
    syscall

    mov r12, qword ptr [rip + .Lscratch_size]
.Lreserve_scratch:
    xor edi, edi
    mov rsi, r12
    mov edx, 3
    mov r10d, 0x4022
    or r8, -1
    xor r9d, r9d
    mov eax, 9
    syscall
    cmp rax, -4096
    jb .Lscratch_reserved
    shr r12, 1
    jnz .Lreserve_scratch
    ud2
.Lscratch_reserved:
    mov qword ptr [rbp + 8], rax
    mov qword ptr [rbp + 88], rax
    mov rdi, r12
    shr rdi, 1
    add rdi, rax
    mov qword ptr [rbp + 48], rdi
    mov qword ptr [rbp + 96], rdi
    lea rdi, [rip + .Lstart_thread]
    mov qword ptr [rbp + 104], rdi
    mov qword ptr [rbp + 80], rbx
    lea rdi, [rax + r12 - 4096]
    mov qword ptr [rbp + 16], rdi
    mov esi, 4096
    xor edx, edx
    mov eax, 10
    syscall

    push rax
    push rax
    mov rsi, rsp
    mov edi, 3
    mov eax, 97
    syscall
    pop rax
    mov ecx, 0x40000000
    cmp rax, rcx
    cmova rax, rcx
    mov rcx, rbx
    sub rcx, rax
    add rcx, 0x10000
    mov qword ptr [rbp + 40], rcx

    push 0x10000
    push 0
    mov eax, dword ptr [rip + .Lsignal_stack]
    push rax
    mov rdi, rsp
    xor esi, esi
    mov eax, 131
    syscall

    lea rax, [rip + .Lon_signal]
    push 0
    push rax
    push 0x0c000004
    push rax
    mov r13d, 0x0b080704
.Lnext_signal:
    movzx edi, r13b
    mov rsi, rsp
    xor edx, edx
    mov r10d, 8
    mov eax, 13
    syscall
    shr r13d, 8
    jnz .Lnext_signal

    mov rsp, rbx
    mov rdi, rbx
    mov eax, dword ptr [rip + .Lentry]
    and rsp, -16
    xor ebp, ebp
    call rax
    ud2

.Lstart_thread:
    mov rsi, qword ptr [rdi]
    mov r8, qword ptr [rdi + 8]
    mov r10, qword ptr [rdi + 16]
    xor edx, edx
    mov edi, 0x2d0f00
    mov eax, 56
    syscall
    test rax, rax
    jz .Lin_thread
    ret
.Lin_thread:
    pop rax
    pop rdi
    call rax
    ud2

.Lon_signal:
    mov r12d, edi
    mov r13, qword ptr [rsi + 16]
    mov r14, rdx
    mov rbp, qword ptr [rdx + 168]
    sub rsp, 0x2000
    mov rdi, rsp
    mov r8d, dword ptr [rip + .Ltext_start]
    neg r8
    add r8, rbp
    mov esi, dword ptr [rip + .Ltrap_table]
.Lnext_function:
    lodsd
    cmp eax, -1
    je .Lnot_a_known_trap
    mov r9d, eax
    xor r10d, r10d
    xor r11d, r11d
.Lnext_entry:
    call .Lread_varint
    mov ebx, eax
    shr eax, 4
    and ebx, 15
    jz .Lnext_function
    cmp ebx, 15
    jne .Ltrap_entry
    mov r10d, eax
    jmp .Lnext_entry
.Ltrap_entry:
    add r9, rax
    call .Lread_varint
    mov ecx, eax
    shr eax, 1
    and ecx, 1
    neg ecx
    xor eax, ecx
    add r11d, eax
    call .Lread_varint
    cmp r9, r8
    jne .Lnext_entry

    push rax
    cmp qword ptr fs:[56], 1
    je .Lreason_written
    lea rsi, [rip + .Lpanic]
    call .Lput_text
    lea rsi, [rip + .Lreasons]
    lea ecx, [rbx - 1]
    call .Lput_nth_text
.Lreason_written:
    pop r9
    test r9d, r9d
    jz .Lpanic_done
    mov eax, 0x20746120
    stosd
    mov esi, dword ptr [rip + .Lfile_names]
    mov ecx, r10d
    call .Lput_nth_text
    mov al, 58
    stosb
    mov eax, r11d
    call .Lput_decimal
    mov al, 58
    stosb
    mov eax, r9d
    call .Lput_decimal
.Lpanic_done:
    mov ebx, 101
.Lfinish:
    mov al, 10
    stosb
    mov r12, rdi
    mov rax, qword ptr fs:[56]
    push 0
.Lnext_output:
    cmp rax, 1
    jbe .Lwrite_outputs
    push qword ptr [rax + 8]
    mov rax, qword ptr [rax]
    jmp .Lnext_output
.Lwrite_outputs:
    pop rax
    test rax, rax
    jz .Lno_pending_output
    mov rsi, qword ptr [rax]
    mov rdx, qword ptr [rax + 8]
    mov edi, 1
    mov eax, 1
    syscall
    jmp .Lwrite_outputs
.Lno_pending_output:
    mov rdi, r12
    mov rsi, rsp
    mov rdx, rdi
    sub rdx, rsi
    mov edi, 2
    mov eax, 1
    syscall
    mov edi, ebx
    mov eax, 231
    syscall
    ud2

.Lnot_a_known_trap:
    cmp r12d, 11
    jne .Lnot_stack_overflow
    mov rax, qword ptr [r14 + 160]
    sub rax, r13
    add rax, 0x100000
    cmp rax, 0x200000
    jbe .Loverflowed
    cmp r13, rbp
    je .Lnot_stack_overflow
    mov eax, dword ptr [rbp]
    cmp eax, 0x24848948
    je .Loverflowed
    and eax, 0x3fff
    cmp eax, 0x2485
    jne .Lnot_stack_overflow
.Loverflowed:
    lea rsi, [rip + .Lstack_overflow]
    call .Lput_text
    jmp .Lpanic_done
.Lnot_stack_overflow:
    lea ebx, [r12 + 128]
    cmp r12d, 4
    jne .Lunknown_signal
    cmp word ptr [rbp], 0x0b0f
    je .Lunknown_signal
    lea rsi, [rip + .Lold_cpu]
    call .Lput_text
    jmp .Lfinish
.Lunknown_signal:
    lea rsi, [rip + .Lfatal]
    call .Lput_text
    mov eax, r12d
    call .Lput_decimal
    lea rsi, [rip + .Lat_pc]
    call .Lput_text
    mov rax, rbp
    call .Lput_hex
    lea rsi, [rip + .Lat_address]
    call .Lput_text
    mov rax, r13
    call .Lput_hex
    jmp .Lfinish

.Lread_varint:
    xor eax, eax
    xor ecx, ecx
.Lvarint_byte:
    movzx edx, byte ptr [rsi]
    inc rsi
    mov r15d, edx
    and edx, 127
    shl edx, cl
    or eax, edx
    add ecx, 7
    test r15b, r15b
    js .Lvarint_byte
    ret

.Lput_nth_text:
    test ecx, ecx
    jz .Lput_text
.Lskip_text:
    lodsb
    test al, al
    jnz .Lskip_text
    dec ecx
    jnz .Lskip_text
.Lput_text:
    lodsb
    stosb
    test al, al
    jnz .Lput_text
    dec rdi
    ret

.Lput_decimal:
    mov ecx, 10
    xor edx, edx
    div ecx
    push rdx
    test eax, eax
    jz .Llast_digit
    call .Lput_decimal
.Llast_digit:
    pop rax
    add al, 48
    stosb
    ret

.Lput_hex:
    mov rdx, rax
    mov ecx, 60
.Lhex_digit:
    mov rax, rdx
    shr rax, cl
    and eax, 15
    cmp al, 10
    jb .Lhex_decimal
    add al, 39
.Lhex_decimal:
    add al, 48
    stosb
    sub ecx, 4
    jns .Lhex_digit
    ret

.Lcompiled_for:
    .asciz "fatal: this program was compiled for "
.Land_needs:
    .asciz " and needs "
.Lalso_needs:
    .asciz ", "
.Lmissing_here:
    .asciz ", which this CPU does not have\n"
.Lpanic:
    .asciz "panic: "
.Lstack_overflow:
    .asciz "panic: stack overflow"
.Lold_cpu:
    .asciz "fatal: illegal instruction (this program needs a CPU with AVX2, BMI2 and FMA)"
.Lfatal:
    .asciz "fatal: signal "
.Lat_pc:
    .asciz " at pc 0x"
.Lat_address:
    .asciz ", address 0x"
.Lreasons:
    .asciz "index out of bounds"
    .asciz "integer overflow"
    .asciz "division by zero"
    .asciz "assertion failed"
    .asciz "entered unreachable code"
    .asciz "shift amount out of range"
    .asciz "value does not fit the target type"
    .asciz "stack overflow"
    .asciz "out of memory"
    .asciz "expected a value"
    .asciz "explicit panic"

.balign 8
.globl dream_start_params
.hidden dream_start_params
dream_start_params:
.Lscratch_size:
    .quad 0
.Lthread_block:
    .long 0
.Lsignal_stack:
    .long 0
.Lentry:
    .long 0
.Ltext_start:
    .long 0
.Ltrap_table:
    .long 0
.Lfile_names:
    .long 0
.Lneeds:
    .zero 384
.globl dream_start_end
.hidden dream_start_end
dream_start_end:
.text
"#
);

unsafe extern "C" {
    static dream_start_begin: u8;
    static dream_start_params: u8;
    static dream_start_end: u8;
}

pub const SCRATCH_SIZE: u64 = 64 << 30;
pub const THREAD_BLOCK_SIZE: u64 = 16 * 8;
pub const SIGNAL_STACK_SIZE: u64 = 0x10000;

const NEEDS_SIZE: usize = 384;
const SAVED_REGISTERS: u8 = 6;
const YMM_SAVED: u8 = 2;
const ZMM_SAVED: u8 = 7;
const END: u8 = 255;

pub struct Params {
    pub scratch_size: u64,
    pub thread_block: u32,
    pub signal_stack: u32,
    pub entry: u32,
    pub text_start: u32,
    pub trap_table: u32,
    pub file_names: u32,
    pub needs: Vec<u8>,
}

pub fn template() -> &'static [u8] {
    let (begin, end) = (&raw const dream_start_begin, &raw const dream_start_end);
    unsafe { std::slice::from_raw_parts(begin, end as usize - begin as usize) }
}

pub fn needs(compiled_for: &str, features: Features) -> Vec<u8> {
    let mut out = compiled_for.as_bytes().to_vec();
    out.push(0);
    let mut need = |word: u8, bit: u8, name: &str| {
        out.extend([word, bit]);
        out.extend(name.as_bytes());
        out.push(0);
    };
    for f in features.iter() {
        let (leaf, bit) = f.place();
        assert!(leaf != Leaf::Extended1, "the start-up code does not read this leaf");
        need(leaf as u8, bit, f.name());
    }
    need(SAVED_REGISTERS, YMM_SAVED, "a system that saves the AVX registers");
    if features.has(Feature::Avx512f) {
        need(SAVED_REGISTERS, ZMM_SAVED, "a system that saves the AVX-512 registers");
    }
    out.push(END);
    assert!(out.len() <= NEEDS_SIZE);
    out
}

pub fn patch(stub: &mut [u8], p: &Params) {
    let at = &raw const dream_start_params as usize - &raw const dream_start_begin as usize;
    stub[at..at + 8].copy_from_slice(&p.scratch_size.to_le_bytes());
    for (i, v) in [p.thread_block, p.signal_stack, p.entry, p.text_start, p.trap_table, p.file_names].into_iter().enumerate() {
        stub[at + 8 + i * 4..][..4].copy_from_slice(&v.to_le_bytes());
    }
    stub[at + 32..][..p.needs.len()].copy_from_slice(&p.needs);
}
