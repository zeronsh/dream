.section .rodata.dream_start,"a",@progbits
.balign 16
.globl dream_start_begin
.hidden dream_start_begin
dream_start_begin:
.Lbegin:
.if FORM == 1
    xor ebp, ebp
    mov r9, rdx
    pop rsi
    mov rdx, rsp
    and rsp, -16
    push rax
    push rsp
    lea rdi, [rip + .Lmain]
    xor ecx, ecx
    xor r8d, r8d
    mov eax, dword ptr [rip + .Limports]
    call qword ptr [rax]
    ud2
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
    mov r13d, dword ptr [rsp]
    mov eax, dword ptr [rsp + 4]
    mov ecx, dword ptr [rsp + 8]
    and eax, 0x20000000
    and ecx, 0xdfffffff
    or eax, ecx
    shl rax, 32
    or r13, rax
    mov rsp, r12
.if FORM == 2
.Lset_slot:
.globl dream_start_slot
.hidden dream_start_slot
    mov rax, qword ptr [rip + 0]
dream_start_slot:
    mov qword ptr fs:[rax], r15
    test r15, r15
    jz .Lattached
    mov qword ptr [r15 + 128], r13
    lea rax, [rip + .Lstart_thread]
    mov qword ptr [r15 + 104], rax

    lea rbp, [rip + .Lbegin]
    add rbp, qword ptr [rip + .Lthread_block]
    mov eax, 1
    xchg dword ptr [rbp], eax
    mov r13d, eax
    test eax, eax
    jnz .Lattached
    lea rax, [rip + .Lon_signal]
    lea rcx, [rip + .Lleave_handler]
    push 0
    push rcx
    push 0x0c000004
    push rax
    mov edi, 4
    lea rdx, [rbp + 8]
    call .Lhandle_signal
    mov edi, 8
    lea rdx, [rbp + 40]
    call .Lhandle_signal
    add rsp, 32
.Lattached:
    mov eax, r13d
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbp
    pop rbx
    ret
.Lhandle_signal:
    lea rsi, [rsp + 8]
    mov r10d, 8
    mov eax, 13
    syscall
    ret
.Lleave_handler:
    mov eax, 15
    syscall
    ud2
.else
.if FORM == 1
    mov rbx, r14
.else
    mov rbx, rsp
.endif

    mov ebp, dword ptr [rip + .Lthread_block]
    mov qword ptr [rbp], rbp
    mov qword ptr [rbp + 128], r13
.if FORM == 1
    mov qword ptr fs:[-8], rbp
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
    mov eax, 97
    syscall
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
    mov rsi, rsp
    mov edi, 9
    mov eax, 97
    syscall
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
    mov r10d, 0x4022
    or r8, -1
    xor r9d, r9d
    mov eax, 9
    syscall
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
    lea rdi, [rip + .Lstart_thread]
    mov qword ptr [rbp + 104], rdi
    mov qword ptr [rbp + 80], rbx
    mov rdi, qword ptr [rbp + 96]
    sub rdi, 4096
    mov esi, 4096
    xor edx, edx
    mov eax, 10
    syscall
    shr r12, 1
    add rdi, r12
    mov qword ptr [rbp + 16], rdi
    mov eax, 10
    syscall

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

.if FORM == 1
    mov rsp, r15
.else
    mov rsp, rbx
.endif
    mov rdi, rbx
    mov eax, dword ptr [rip + .Lentry]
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
    mov eax, dword ptr [rip + .Lthread_block]
    mov rcx, qword ptr [rax + 128]
    mov qword ptr [rdi + 128], rcx
    mov rcx, qword ptr [rax + 104]
    mov qword ptr [rdi + 104], rcx
    mov rcx, qword ptr [rax + 80]
    mov qword ptr [rdi + 80], rcx
.Lset_free:
    mov eax, 1
    ret
.endif

.Lstart_thread:
.if FORM != 0
    push rax
    mov rax, qword ptr [rdi]
.if FORM == 1
    mov qword ptr fs:[-8], rax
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

.Lon_signal:
.if FORM == 2
    push rdi
    push rsi
    push rdx
.endif
    mov r12d, edi
    mov r13, qword ptr [rsi + 16]
    mov r14, rdx
    mov rbp, qword ptr [rdx + 168]
    sub rsp, 0x2000
    mov rdi, rsp
.if FORM == 2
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
.if FORM == 0
    cmp qword ptr fs:[56], 1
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
.if FORM == 2
    lea rsi, [rip + .Lbegin]
    add rsi, qword ptr [rip + .Lfile_names]
.else
    mov esi, dword ptr [rip + .Lfile_names]
.endif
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
.if FORM == 0
    mov rax, qword ptr fs:[56]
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
.if FORM == 2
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
    mov edi, ebx
    mov eax, 231
    syscall
    ud2

.if FORM != 0
.Lpending_output:
.if FORM == 1
    mov rax, qword ptr fs:[-8]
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
    add rsp, 0x2000
    pop rdx
    pop rsi
    pop rdi
    lea rcx, [rip + .Lbegin]
    add rcx, qword ptr [rip + .Lthread_block]
    lea r8, [rcx + 8]
    lea r9, [rcx + 40]
    cmp edi, 4
    cmove r9, r8
    mov rax, qword ptr [r9]
    cmp rax, 1
    ja .Lother_handler
    mov rsi, r9
    xor edx, edx
    mov r10d, 8
    mov eax, 13
    syscall
    ret
.Lother_handler:
    jmp rax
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
    cmp rax, 4096
    jb .Llong_text
    mov rax, r13
    sub rax, qword ptr [rcx + 96]
    cmp rax, -4096
    jae .Llong_text
.Lnot_a_long_text:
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
    lea rsi, [rip + .Lat_address]
    call .Lput_text
    mov rax, r13
    call .Lput_hex
    jmp .Lfinish
.endif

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
.if FORM != 2
.Ltext_too_long:
    .asciz "panic: out of memory: a text is longer than the room for texts"
.endif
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
.if FORM != 2
.Lscratch_size:
    .quad 0
.endif
.if FORM == 2
.Lthread_block:
    .quad 0
.Ltrap_table:
    .quad 0
.Lfile_names:
    .quad 0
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
.endif
.endif
.Lneeds:
    .zero 384
.globl dream_start_end
.hidden dream_start_end
dream_start_end:
.text
