.set RELR, 4
.set RELR_END, 8
.set RELA_END, 12
.set FIXED, 16
.set FIXED_SIZE, 20
.set START, 24
.set RELA_SIZE, 24
.set WORDS_OF_BITS, 63
.set CALL_MPROTECT, 10
.set READ, 1
.set WRITE, 2
.ifndef HOSTED
.set HOSTED, 0
.endif

.macro PROTECT how
    mov esi, dword ptr [r9 + FIXED_SIZE]
    mov eax, dword ptr [r9 + FIXED]
    add rdi, rax
    mov edx, \how
    mov eax, CALL_MPROTECT
    syscall
.endm

.section .rodata.dream_rebase,"a",@progbits
.balign 16
.globl dream_rebase_begin
.hidden dream_rebase_begin
.globl dream_rebase_end
.hidden dream_rebase_end
dream_rebase_begin:
.Lbegin:
.if HOSTED
    push rdx
.endif
    lea r9, [rip + .Lparams]
    lea rdi, [rip + .Lbegin]
    mov eax, dword ptr [r9]
    sub rdi, rax
.if HOSTED
    mov r10, rdi
    PROTECT READ | WRITE
    mov rdi, r10
.endif
    mov esi, dword ptr [r9 + RELR]
    add rsi, rdi
    mov ecx, dword ptr [r9 + RELR_END]
    add rcx, rdi
.Lnext:
    cmp rsi, rcx
    jae .Lsingle
    lodsq
    test al, 1
    jnz .Lbits
    lea rdx, [rdi + rax]
    add qword ptr [rdx], rdi
    add rdx, 8
    jmp .Lnext
.Lbits:
    mov r8, rdx
.Lnext_bit:
    shr rax, 1
    jz .Lno_more_bits
    test al, 1
    jz .Lnot_this
    add qword ptr [r8], rdi
.Lnot_this:
    add r8, 8
    jmp .Lnext_bit
.Lno_more_bits:
    add rdx, WORDS_OF_BITS * 8
    jmp .Lnext
.Lsingle:
    mov ecx, dword ptr [r9 + RELA_END]
    add rcx, rdi
.Lnext_single:
    cmp rsi, rcx
    jae .Ldone
    mov rax, qword ptr [rsi]
    mov rdx, qword ptr [rsi + 16]
    add rdx, rdi
    mov qword ptr [rdi + rax], rdx
    add rsi, RELA_SIZE
    jmp .Lnext_single
.Ldone:
    mov r8d, dword ptr [r9 + START]
    add r8, rdi
    PROTECT READ
.if HOSTED
    pop rdx
.endif
    jmp r8
.balign 4, 0xcc
.Lparams:
    .zero 28
dream_rebase_end:
