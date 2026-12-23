.section .rodata.dream_bare,"a",@progbits
.balign 16
.globl dream_bare_begin
.hidden dream_bare_begin
.set DATA_END, 40
.set IMAGE_END, 48
.set BLOCK, 56
.set TABLES, 64
.set STACK_TOP, 88
.set ENTRY, 144
.set REGISTERS, 152
.set MACHINE, 160
.set COPY_OF_PAGE_0, 12288
.set SEGMENTS, 200
.set WORD_FEATURES, 128
.set WORD_READ_FEATURES, 1744
.set WORD_GIVEN, 1872
.set PAGE, 4096
.set PRESENT_AND_WRITABLE, 3
.set LARGE, 0x83
.set CONTROL_4, 0x406b0
.set CONTROL_0, 0x80010033
.set EXTENDED_FEATURES, 0xc0000080
.set LONG_MODE_AND_NO_EXECUTE, 0x900
.set BASE_OF_FS, 0xc0000100
.set SERIAL, 0x3f8
.code32
dream_bare_begin:
.Lbegin:
    mov ebp, 0
    cli
    cld
    mov esi, ebx
    mov edi, dword ptr [ebp + DATA_END]
    mov ecx, dword ptr [ebp + IMAGE_END]
    sub ecx, edi
    xor eax, eax
    rep stosb
    mov edx, esi
    xor esi, esi
    mov edi, dword ptr [ebp + MACHINE]
    add edi, COPY_OF_PAGE_0
    mov ecx, PAGE / 4
    rep movsd
    mov esi, edx
    mov esp, dword ptr [ebp + STACK_TOP]

    mov edi, dword ptr [ebp + TABLES]
    lea eax, [edi + PAGE + PRESENT_AND_WRITABLE]
    mov dword ptr [edi], eax
    mov cr3, edi
.Lnext_gigabyte:
    add eax, PAGE
    mov dword ptr [edi + PAGE + ecx * 8], eax
    inc ecx
    cmp ecx, 4
    jne .Lnext_gigabyte
    mov eax, LARGE
.Lnext_part:
    mov dword ptr [edi + 2 * PAGE], eax
    add edi, 8
    add eax, 0x200000
    jnc .Lnext_part

    mov eax, CONTROL_4
    mov cr4, eax
    mov ecx, EXTENDED_FEATURES
    rdmsr
    or eax, LONG_MODE_AND_NO_EXECUTE
    wrmsr
    mov eax, CONTROL_0
    mov cr0, eax
    lea eax, [ebp + SEGMENTS]
    push eax
    push 23 << 16
    lgdt [esp + 2]
    push 8
    call .Lfar
.code64
    mov eax, 16
    mov ds, eax
    mov es, eax
    mov ss, eax
    xor eax, eax
    mov fs, eax
    mov gs, eax
    lea rbp, [rip + .Llayout]
    mov rsp, qword ptr [rbp + STACK_TOP]
    mov rbx, qword ptr [rbp + BLOCK]
    mov qword ptr [rbx], rbx
    mov esi, esi
    mov qword ptr [rbx + WORD_GIVEN], rsi
    mov rax, rbx
    xor edx, edx
    mov ecx, BASE_OF_FS
    wrmsr

    mov eax, 1
    cpuid
    bt ecx, 27
    jnc .Lcheck_cpu
    mov eax, 13
    xor ecx, ecx
    cpuid
    and eax, dword ptr [rbp + REGISTERS]
    xor edx, edx
    xor ecx, ecx
    xsetbv
.Lcheck_cpu:
    READ_CPU_AND_NEEDS
    sub rdx, rsi
    mov rcx, rdx
    mov edx, SERIAL
    rep outsb
.Lhalt:
    cli
    hlt
    jmp .Lhalt
.Lcpu_is_sufficient:
    FEATURES_IN_R13
    lea rdi, [rip + .Llayout]
    mov rsp, qword ptr [rdi + STACK_TOP]
    mov rax, qword ptr [rdi + BLOCK]
    mov qword ptr [rax + WORD_FEATURES], r13
    lea rcx, [rip + .Lread_features]
    mov qword ptr [rax + WORD_READ_FEATURES], rcx
    xor ebp, ebp
    call qword ptr [rdi + ENTRY]
    jmp .Lhalt
.Lread_features:
    mov rax, qword ptr fs:[0]
    mov rax, qword ptr [rax + WORD_FEATURES]
    ret
.Lput_text:
    lodsb
    stosb
    test al, al
    jnz .Lput_text
    dec rdi
    ret
.code32
.Lfar:
    retf
.code64
.Lcompiled_for:
    .asciz "fatal: this program was compiled for "
.Land_needs:
    .asciz " and needs "
.Lalso_needs:
    .asciz ", "
.Lmissing_here:
    .asciz ", which this CPU does not have\n"
.balign 8
.globl dream_bare_params
.hidden dream_bare_params
dream_bare_params:
.Llayout:
    .zero 200
.Lsegments:
    .quad 0
    .quad 0x00af9b000000ffff
    .quad 0x00cf93000000ffff
.Lneeds:
    .zero 384
.globl dream_bare_end
.hidden dream_bare_end
dream_bare_end:
.text
