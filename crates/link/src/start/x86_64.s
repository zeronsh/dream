.ifndef ANDROID
.set ANDROID, 0
.endif
.if ANDROID
.set GUARD, 16384
.else
.set GUARD, 4096
.endif
.if FORM == 2 || ANDROID
.set RELATIVE, 1
.else
.set RELATIVE, 0
.endif
.set FIRST_IMPORT, 0
.set SET_ABORT_MESSAGE, 0
.set KEY_CREATE, 8
.set SET_SPECIFIC, 16
.set GET_SPECIFIC, 24
.set KEY_OF_PLACE, 8
.set KEY_OF_END, 12
.set HAS_ENDED, 2
.set MARK_OF_THIS_LIBRARY, 0x6b636f6c62
.set MOST_SEARCHED, 0x40000
.set NOT_READABLE, -14
.set WORD_LIBRARY, 1304
.set WORD_RESCUE, 1312
.set TELLER, 128
.set NAMES_LIBRARIES, 152
.set SIZE_OF_CALL, 5

.macro ADDRESS_OF param, wide, narrow
.if RELATIVE
    lea \wide, [rip + .Lbegin]
    add \wide, qword ptr [rip + \param]
.else
    mov \narrow, dword ptr [rip + \param]
.endif
.endm

.macro CALL_C function
    mov rbp, rsp
    and rsp, -16
    call qword ptr [rax + \function]
    mov rsp, rbp
.endm

.section .rodata.dream_start,"a",@progbits
.balign 16
.globl dream_start_begin
.hidden dream_start_begin
dream_start_begin:
.Lbegin:
.if FORM == 1 && ANDROID
    xor ebp, ebp
    mov rdi, rsp
    and rsp, -16
    xor esi, esi
    lea rdx, [rip + .Lmain]
    lea rcx, [rip + .Lnothing_to_run]
    ADDRESS_OF .Limports, rax, eax
    call qword ptr [rax + FIRST_IMPORT]
    ud2
.elseif FORM == 1
    xor ebp, ebp
.if BSD
    mov rax, rdi
    mov rcx, rsi
    mov edi, dword ptr [rax]
    lea rsi, [rax + 8]
    lea rdx, [rsi + rdi * 8 + 8]
    and rsp, -16
    lea r8, [rip + .Lmain]
    xor r9d, r9d
.else
    mov r9, rdx
    pop rsi
    mov rdx, rsp
    and rsp, -16
    push rax
    push rsp
    lea rdi, [rip + .Lmain]
    xor ecx, ecx
    xor r8d, r8d
.endif
    mov eax, dword ptr [rip + .Limports]
    call qword ptr [rax]
    ud2
.endif
.if FORM == 1
.Lmain:
    mov r15, rsp
    lea r14, [rsi - 8]
.endif
.if FORM == 2
    push rbx
    push rbp
    push r12
    push r13
    push r14
    push r15
    mov r15, rdi
    mov r12, rsp
    test r15, r15
    jz .Lset_slot
.endif
.if FORM != 0
    mov r12, rsp
    READ_CPU_AND_NEEDS
    sub rdx, rsi
    mov edi, 2
    ASK 1, 4
    mov edi, 132
    ASK 231, 1
    ud2
.Lcpu_is_sufficient:
    FEATURES_IN_R13
    mov rsp, r12
.endif
.if FORM == 2 && ANDROID
.Lset_slot:
    call .Lset_thread
.elseif FORM == 2
.Lset_slot:
.globl dream_start_slot
.hidden dream_start_slot
    mov rax, qword ptr [rip + 0]
dream_start_slot:
    mov qword ptr fs:[rax], r15
.endif
.if FORM == 2
    test r15, r15
    jnz .Lset_block
.if ANDROID
    mov edi, dword ptr [rcx + KEY_OF_END]
    mov esi, HAS_ENDED
    ADDRESS_OF .Limports, rax, eax
    CALL_C SET_SPECIFIC
.else
    mov byte ptr fs:[rax + 8], 2
.endif
    jmp .Lattached
.Lset_block:
.if ANDROID
    mov edi, dword ptr [rcx + KEY_OF_END]
    ADDRESS_OF .Limports, rax, eax
    CALL_C GET_SPECIFIC
    mov r14, rax
.else
    movzx r14d, byte ptr fs:[rax + 8]
.endif
    mov qword ptr [r15 + 128], r13
    lea rax, [rip + .Lstart_thread]
    mov qword ptr [r15 + 104], rax

    lea rbp, [rip + .Lbegin]
    add rbp, qword ptr [rip + .Lthread_block]
    mov qword ptr [r15 + WORD_LIBRARY], rbp
    lea rax, [rip + .Lrescue]
    mov qword ptr [r15 + WORD_RESCUE], rax
    mov eax, 1
    xchg dword ptr [rbp], eax
    mov r13d, eax
.Lattached:
    lea eax, [r13 + r14]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbp
    pop rbx
    ret
.Lrescue:
    push rbx
    push rbp
    push r12
    push r13
    push r14
    push r15
    push rdi
    lea rax, [rip + .Lrescued]
    mov qword ptr [rdi], rax
    mov qword ptr [rdi + 8], rsp
    call rsi
    xor eax, eax
.Lrescued:
    pop rcx
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbp
    pop rbx
    ret
.else
.if FORM == 1
    mov rbx, r14
.elseif BSD
    mov rbx, rdi
.else
    mov rbx, rsp
.endif

    ADDRESS_OF .Lthread_block, rbp, ebp
    mov qword ptr [rbp], rbp
.if FORM == 0
    lea rax, [rbp + 2048]
    mov qword ptr [rbp + 1736], rax
    lea rax, [rip + .Lfeatures]
    mov qword ptr [rbp + 1744], rax
.else
    mov qword ptr [rbp + 128], r13
.endif
.if FORM == 1
    mov qword ptr fs:[-8], rbp
.elseif BSD
    push rbp
    mov rsi, rsp
    mov edi, 129
    ASK 0, 165
    pop rax
.else
    mov rsi, rbp
    mov edi, 0x1002
    mov eax, 158
    syscall
.endif

    push -1
    push -1
    mov rsi, rsp
    mov edi, 3
    ASK 97, 194
    pop r13
    push -1
    mov eax, 0x40000000
    cmp r13, rax
    cmova r13, rax
    mov rcx, rbx
    sub rcx, r13
    add rcx, 0x10000
    mov qword ptr [rbp + 40], rcx
    mov eax, 0x10000
    cmp r13, rax
    cmovb r13, rax
.if FORM == 0
    cmp qword ptr [rip + .Lscratch_size], 0
    je .Lno_texts
.endif
    mov rsi, rsp
    mov edi, 9 + BSD
    ASK 97, 194
    pop rax
    pop rcx
    mov r12, qword ptr [rip + .Lscratch_size]
    cmp rax, -1
    je .Lreserve_scratch
    shr rax, 4
    mov r13, rax
    cmp r12, rax
    cmova r12, rax
    jmp .Lreserve_whole_pages
.Lreserve_scratch:
    xor edi, edi
    mov rsi, r12
    mov edx, 3
.if BSD
    mov r10d, 0x1002
.else
    mov r10d, 0x4022
.endif
    or r8, -1
    xor r9d, r9d
    ASK 9, 477
    cmp rax, -4096
    jb .Lscratch_reserved
.Lreserve_less:
    shr r12, 1
    cmp r12, r13
    cmova r12, r13
.Lreserve_whole_pages:
    and r12, -0x10000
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
    mov rdi, qword ptr [rbp + 96]
    sub rdi, GUARD
    mov esi, GUARD
    xor edx, edx
    ASK 10, 74
    shr r12, 1
    add rdi, r12
    mov qword ptr [rbp + 16], rdi
.if BSD
    xor edx, edx
.endif
    ASK 10, 74

.Lno_texts:
    lea rdi, [rip + .Lstart_thread]
    mov qword ptr [rbp + 104], rdi
    mov qword ptr [rbp + 80], rbx

.if BSD
    push 0
    push 0x10000
.else
    push 0x10000
    push 0
.endif
    ADDRESS_OF .Lsignal_stack, rax, eax
    push rax
    mov rdi, rsp
    xor esi, esi
    ASK 131, 53

    lea rax, [rip + .Lon_signal]
    push 0
.if BSD
    push 0
    push 0x41
    push rax
    mov r13d, 0x0b080a04
.else
    push rax
    push 0x0c000004
    push rax
    mov r13d, 0x0b080704
.endif
.Lnext_signal:
    movzx edi, r13b
    mov rsi, rsp
    xor edx, edx
    mov r10d, 8
    ASK 13, 416
    shr r13d, 8
    jnz .Lnext_signal

.if FORM == 0
.Lprobe:
    mov eax, 1
    lzcnt eax, eax
    cmp eax, 31
    jne .Lprobe_fails
    xor ecx, ecx
    tzcnt eax, ecx
    cmp eax, 32
    jne .Lprobe_fails
    popcnt eax, eax
    movbe ecx, dword ptr [rsp]
    andn eax, eax, ecx
    rorx eax, eax, 7
    vpaddd ymm0, ymm0, ymm0
    vfmadd231ps ymm0, ymm0, ymm0
    vcvtph2ps ymm0, xmm0
    vzeroall
.Lprobe_end:
    xor r14d, r14d
    cmp dword ptr [rip + .Lneeds_more], r14d
    jne .Lread_cpu
.Lprobed:
.endif

.if FORM == 1
    mov rsp, r15
.else
    mov rsp, rbx
.endif
    mov rdi, rbx
    ADDRESS_OF .Lentry, rax, eax
    and rsp, -16
    xor ebp, ebp
    call rax
    ud2
.endif

.if FORM == 1
.globl dream_start_attach
.hidden dream_start_attach
dream_start_attach:
    mov qword ptr fs:[-8], rdi
    test rdi, rdi
    jz .Lset_free
    ADDRESS_OF .Lthread_block, rax, eax
    mov rcx, qword ptr [rax + 128]
    mov qword ptr [rdi + 128], rcx
    mov rcx, qword ptr [rax + 104]
    mov qword ptr [rdi + 104], rcx
    mov rcx, qword ptr [rax + 80]
    mov qword ptr [rdi + 80], rcx
    mov eax, 1
    or eax, dword ptr fs:[-16]
    ret
.Lset_free:
    mov dword ptr fs:[-16], 2
    ret
.endif

.Lstart_thread:
.if FORM != 0
    push rax
    mov rax, qword ptr [rdi]
.if FORM == 1
    mov qword ptr fs:[-8], rax
.elseif ANDROID
    push rdi
    push r15
    mov r15, rax
    call .Lset_thread
    pop r15
    pop rdi
.else
.globl dream_start_other_slot
.hidden dream_start_other_slot
    mov rcx, qword ptr [rip + 0]
dream_start_other_slot:
    mov qword ptr fs:[rcx], rax
.endif
    mov rax, qword ptr [rdi + 8]
    mov rdi, qword ptr [rdi + 16]
    call rax
    xor eax, eax
    pop rcx
    ret
.elseif BSD
    xor eax, eax
    mov ecx, 8
.Lclear_wishes:
    push rax
    dec ecx
    jnz .Lclear_wishes
    push qword ptr [rdi + 8]
    push 4096
    mov rsi, qword ptr [rdi]
    lea rcx, [rsi - 4096]
    push rcx
    push rsi
    lea rax, [rip + .Lin_thread]
    push rax
    mov rdi, rsp
    mov esi, 104
    ASK 0, 455
    add rsp, 104
    test rax, rax
    jnz .Lno_thread
    mov eax, 1
.Lno_thread:
    ret
.Lin_thread:
    mov rsp, rdi
    pop rax
    pop rdi
    call rax
    ud2
.else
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
.endif

.if FORM == 0
.Lfeatures:
    push rbx
    mov eax, 1
    xor ecx, ecx
    cpuid
    mov esi, ecx
    mov eax, 7
    xor ecx, ecx
    cpuid
    and ebx, 0x20000000
    and ecx, 0xdfffffff
    mov edi, ecx
    xor ecx, ecx
    xgetbv
    not eax
    test al, 0xe6
    jz .Lwide_registers_are_saved
    and edi, 0xffffa7bd
.Lwide_registers_are_saved:
    or ebx, edi
    shl rbx, 32
    mov eax, esi
    or rax, rbx
    pop rbx
    ret
.Lprobe_fails:
    mov r14d, 1
    cmp dword ptr [rip + .Lneeds_more], 0
    jne .Lread_cpu
.Lcpu_is_old:
    sub rsp, 0x100
    mov rdi, rsp
    lea rsi, [rip + .Lold_cpu]
    call .Lput_text
    mov al, 10
    stosb
    mov rsi, rsp
    mov rdx, rdi
.Lsay_what_is_missing:
    sub rdx, rsi
    mov edi, 2
    ASK 1, 4
    mov edi, 132
    ASK 231, 1
    ud2
.endif

.if FORM == 2
.Lon_trap:
    test byte ptr [rsp - 0x1000], 0
    test byte ptr [rsp - 0x2000], 0
    test byte ptr [rsp - 0x3000], 0
    mov rbp, qword ptr [rsp]
    sub rbp, SIZE_OF_CALL
    lea rdi, [rsp - 0x2100]
    and rdi, -16
.else
.Lon_signal:
.if FORM == 0
    mov rcx, qword ptr [rdx + 168 + 8 * BSD]
    lea rax, [rip + .Lprobe]
    cmp rcx, rax
    jb .Lnot_probing
    lea rax, [rip + .Lprobe_end]
    cmp rcx, rax
    jb .Lprobe_fails
.Lnot_probing:
.endif
    mov r12d, edi
    mov r13, qword ptr [rsi + 16 + 8 * BSD]
    mov r14, rdx
    mov rbp, qword ptr [rdx + 168 + 8 * BSD]
    sub rsp, 0x2000
    mov rdi, rsp
.endif
.if RELATIVE
    lea r8, [rip + .Lbegin]
    mov rsi, r8
    add rsi, qword ptr [rip + .Ltrap_table]
    neg r8
    add r8, rbp
.else
    mov r8d, dword ptr [rip + .Ltext_start]
    neg r8
    add r8, rbp
    mov esi, dword ptr [rip + .Ltrap_table]
.endif
    FIND_TRAP

.if FORM == 2
    mov rsp, rdi
.endif
    push rax
.if FORM == 0
    mov rax, qword ptr fs:[0]
    cmp qword ptr [rax + 56], 1
.else
    call .Lpending_output
    cmp rax, 1
.endif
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
    ADDRESS_OF .Lfile_names, rsi, esi
    PUT_PLACE_OF_TRAP
.Lpanic_done:
    mov ebx, 101
.Lfinish:
    mov al, 10
    stosb
    mov r12, rdi
.if FORM == 2
    lea rax, [rip + .Lbegin]
    add rax, qword ptr [rip + .Lthread_block]
    cmp qword ptr [rax + TELLER], 0
    jne .Lno_pending_output
.endif
.if FORM == 0
    mov rax, qword ptr fs:[0]
    mov rax, qword ptr [rax + 56]
.else
    call .Lpending_output
.endif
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
    ASK 1, 4
    jmp .Lwrite_outputs
.Lno_pending_output:
.if FORM == 2
    lea rax, [rip + .Lbegin]
    add rax, qword ptr [rip + .Lthread_block]
    mov rax, qword ptr [rax + TELLER]
    test rax, rax
    jz .Lnobody_to_tell
    mov rdi, rsp
    lea rsi, [r12 - 1]
    sub rsi, rdi
    mov rbp, rsp
    and rsp, -16
    call rax
    mov rsp, rbp
    test rax, rax
    jz .Lnobody_goes_on
    mov rsp, qword ptr [rax + 8]
    jmp qword ptr [rax]
.Lnobody_to_tell:
.endif
    mov rdi, r12
    mov rsi, rsp
    mov rdx, rdi
    sub rdx, rsi
    mov edi, 2
    ASK 1, 4
.Lnobody_goes_on:
.if FORM == 2 && ANDROID
    cmp byte ptr [rsp], ' '
    je .Lhas_last_words
    mov byte ptr [r12 - 1], 0
    mov rdi, rsp
    call .Lset_abort_message
.Lhas_last_words:
.endif
.if FORM == 2
.if BSD
    push 0
    mov rdi, rsp
    ASK 0, 432
    pop rdi
    mov esi, 6
    ASK 0, 433
.else
    mov eax, 39
    syscall
    mov ebp, eax
    mov eax, 186
    syscall
    mov edi, ebp
    mov esi, eax
    mov edx, 6
    mov eax, 234
    syscall
.endif
.endif
    mov edi, ebx
    ASK 231, 1
    ud2

.if FORM != 0
.Lpending_output:
.if FORM == 1
    mov rax, qword ptr fs:[-8]
.elseif ANDROID
    ADDRESS_OF .Lthread_slot, rax, eax
    mov rax, qword ptr [rax]
    mov rax, qword ptr fs:[rax]
.else
.globl dream_start_last_slot
.hidden dream_start_last_slot
    mov rax, qword ptr [rip + 0]
dream_start_last_slot:
    mov rax, qword ptr fs:[rax]
.endif
    test rax, rax
    jz .Lno_block
    mov rax, qword ptr [rax + 56]
.Lno_block:
    ret
.endif

.Lnot_a_known_trap:
.if FORM == 2
    ud2
.else
    cmp r12d, 11
    jne .Lnot_stack_overflow
.if FORM == 1
    mov rcx, qword ptr fs:[-8]
.else
    mov rcx, qword ptr fs:[0]
.endif
    test rcx, rcx
    jz .Lnot_a_long_text
    mov rdx, qword ptr [rcx + 16]
    test rdx, rdx
    jz .Lnot_a_long_text
    mov rax, r13
    sub rax, rdx
    cmp rax, GUARD
    jb .Llong_text
    mov rax, r13
    sub rax, qword ptr [rcx + 96]
    cmp rax, -GUARD
    jae .Llong_text
.Lnot_a_long_text:
    mov rax, qword ptr [r14 + 160 + 40 * BSD]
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
.Llong_text:
    lea rsi, [rip + .Ltext_too_long]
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
.if FORM == 1 && !BSD
    ADDRESS_OF .Lthread_block, rax, eax
    mov rax, qword ptr [rax + NAMES_LIBRARIES]
    test rax, rax
    jz .Llibrary_is_named
    push rbx
    push r13
    mov rsi, rdi
    mov rdi, rbp
    mov rbp, rsp
    and rsp, -16
    call rax
    mov rsp, rbp
    pop r13
    pop rbx
    mov rdi, rax
.Llibrary_is_named:
.endif
    lea rsi, [rip + .Lat_address]
    call .Lput_text
    mov rax, r13
    call .Lput_hex
    jmp .Lfinish
.endif

.if FORM == 2 && ANDROID
.Lset_abort_message:
    push rbp
    mov rbp, rsp
    and rsp, -16
    ADDRESS_OF .Limports, rax, eax
    call qword ptr [rax + SET_ABORT_MESSAGE]
    mov rsp, rbp
    pop rbp
    ret

.Lset_thread:
    push rbp
    mov rbp, rsp
    and rsp, -16
    ADDRESS_OF .Lthread_slot, rcx, ecx
    mov edi, dword ptr [rcx + KEY_OF_PLACE]
    mov rsi, r15
    ADDRESS_OF .Limports, rax, eax
    call qword ptr [rax + SET_SPECIFIC]
    test eax, eax
    jnz .Lno_place
    ADDRESS_OF .Lthread_slot, rcx, ecx
    mov rax, qword ptr [rcx]
    cmp qword ptr fs:[rax], r15
    jne .Lno_place
    mov rsp, rbp
    pop rbp
    ret

.globl dream_start_loaded
.hidden dream_start_loaded
dream_start_loaded:
    push rbx
    push rbp
    push r12
    push r13
    push r14
    ADDRESS_OF .Lthread_slot, rbx, ebx
    ADDRESS_OF .Limports, rbp, ebp
    lea rdi, [rbx + KEY_OF_END]
    xor esi, esi
    call qword ptr [rbp + KEY_CREATE]
    test eax, eax
    jnz .Lno_place
    lea rdi, [rbx + KEY_OF_PLACE]
    xor esi, esi
    call qword ptr [rbp + KEY_CREATE]
    test eax, eax
    jnz .Lno_place
    movabs r14, MARK_OF_THIS_LIBRARY
    mov edi, dword ptr [rbx + KEY_OF_PLACE]
    mov rsi, r14
    call qword ptr [rbp + SET_SPECIFIC]
    test eax, eax
    jnz .Lno_place
    mov r13, qword ptr fs:[0]
    xor r12d, r12d
    jmp .Llook_at_word
.Lnext_word:
    add r12, 8
    cmp r12, MOST_SEARCHED
    jae .Lno_place
    lea rsi, [r13 + r12]
    test esi, 0xfff
    jnz .Llook_at_word
    mov edi, -1
    xor edx, edx
    mov r10d, 8
    mov eax, 14
    syscall
    cmp eax, NOT_READABLE
    je .Lno_place
.Llook_at_word:
    cmp qword ptr [r13 + r12], r14
    jne .Lnext_word
    mov edi, dword ptr [rbx + KEY_OF_PLACE]
    xor esi, esi
    call qword ptr [rbp + SET_SPECIFIC]
    cmp qword ptr [r13 + r12], 0
    je .Lplace_found
    mov edi, dword ptr [rbx + KEY_OF_PLACE]
    mov rsi, r14
    call qword ptr [rbp + SET_SPECIFIC]
    jmp .Lnext_word
.Lplace_found:
    mov qword ptr [rbx], r12
    pop r14
    pop r13
    pop r12
    pop rbp
    pop rbx
    ret
.Lno_place:
    lea rdi, [rip + .Lno_place_for_thread]
    call .Lset_abort_message
    ud2
.Lno_place_for_thread:
    .asciz "panic: this system has no place for the memory of a thread of Dream"
.endif

    ROUTINES_FOR_TEXT

    TEXTS
.if FORM != 0
    TEXTS_ABOUT_NEEDS
.endif
.if FORM == 1 && ANDROID
.balign 8
.Lnothing_to_run:
    .zero 64
.endif
.if FORM == 2
.balign 8
    jmp .Lon_trap
.endif
.balign 8
.globl dream_start_params
.hidden dream_start_params
dream_start_params:
.if FORM != 2
.Lscratch_size:
    .quad 0
.endif
.if RELATIVE
.Lthread_block:
    .quad 0
.Ltrap_table:
    .quad 0
.Lfile_names:
    .quad 0
.if ANDROID
.Limports:
    .quad 0
.if FORM == 1
.Lsignal_stack:
    .quad 0
.Lentry:
    .quad 0
.else
.Lthread_slot:
    .quad 0
.endif
.endif
.else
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
.if FORM == 1
.Limports:
    .quad 0
.else
.Lneeds_more:
    .long 0
    .long 0
.endif
.endif
.globl dream_start_explains
.hidden dream_start_explains
dream_start_explains:
.if FORM == 0
.Lread_cpu:
    mov r12, rsp
    mov r15, rbx
    READ_CPU_AND_NEEDS
    jmp .Lsay_what_is_missing
.Lcpu_is_sufficient:
    mov rsp, r12
    mov rbx, r15
    test r14d, r14d
    jz .Lprobed
    jmp .Lcpu_is_old
    TEXTS_ABOUT_NEEDS
.endif
.Lneeds:
.globl dream_start_end
.hidden dream_start_end
dream_start_end:
.text
