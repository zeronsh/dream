.ifndef LIBRARY
.set LIBRARY, 0
.endif
.ifndef ARCHIVE
.set ARCHIVE, 0
.endif
.if LIBRARY
.set FORM, 2
.else
.set FORM, 3
.endif
.set VIRTUAL_ALLOC, 0
.set VIRTUAL_QUERY, 8
.set ADD_HANDLER, 16
.set KEEP_FOR_HANDLER, 24
.set REMOVE_HANDLER, 24
.set STANDARD_FILE, 32
.set WRITE_FILE, 40
.set END_PROCESS, 48
.set FREE_ENDS_OF_THREADS, 56
.set VIRTUAL_FREE, 64

.set RESERVE, 0x2000
.set COMMIT, 0x1000
.set RELEASE, 0x8000
.set READ_WRITE, 4
.set NO_ACCESS, 1
.set AT_ONCE, 0x100000
.set ROOM_FOR_HANDLER, 0x8000
.set BLOCK_WORDS, 18
.set FIRST_BLOCK, 192
.set INDEX_OF_BLOCKS, -64
.set PLACE_OF_BLOCK, -56
.set OWN_HANDLER, -48
.set PLACE_AMONG_THOSE_OF_HOST, -40
.set ENDS_OF_THREADS, 160
.set RESERVATIONS, 2240
.set LEAST_AT_ONCE, 0x10000
.set THREAD_COMES_OR_GOES, 2
.set IS_EXECUTED, 8
.set WORD_LIBRARY, 1304
.set WORD_RESCUE, 1312
.set LIBRARY_IN_FIRST_BLOCK, 1280
.set TELLER, FIRST_BLOCK + LIBRARY_IN_FIRST_BLOCK + 128
.set UNLOADER, FIRST_BLOCK + 1416
.set SIZE_OF_CALL, 5
.set ROOM_FOR_VECTORS, 200

.macro SYSTEM function
    lea rax, [rip + .Lbegin]
    movsxd r10, dword ptr [rip + .Limports]
    call qword ptr [rax + r10 + \function]
.endm
.macro WORDS_OF_PROCESS register, free
    lea \register, [rip + .Lbegin]
    movsxd \free, dword ptr [rip + .Lwords_of_process]
    add \register, \free
.endm
.macro THREAD_BLOCK register
.if ARCHIVE
    push rdx
    WORDS_OF_PROCESS rdx, \register
    mov \register, qword ptr [rdx + PLACE_OF_BLOCK]
    add \register, qword ptr gs:[0x58]
    mov \register, qword ptr [\register]
    add \register, qword ptr [rdx + PLACE_AMONG_THOSE_OF_HOST]
    pop rdx
    add \register, qword ptr [\register]
.else
.if LIBRARY
    movsxd \register, dword ptr [rip + .Lwords_of_process]
    push rdx
    lea rdx, [rip + .Lbegin]
    mov \register, qword ptr [\register + rdx + PLACE_OF_BLOCK]
    pop rdx
    add \register, qword ptr gs:[0x58]
.else
    mov \register, qword ptr gs:[0x58]
.endif
    mov \register, qword ptr [\register]
.endif
.endm
.macro PREPARE_STACK_OF_THREAD
    mov rax, qword ptr gs:[0x30]
    mov rax, qword ptr [rax + 0x1478]
    add rax, 0x10000
    mov qword ptr [rbp + 40], rax
.if LIBRARY == 0
    lea rcx, [rsp + 32]
    mov dword ptr [rcx], ROOM_FOR_HANDLER
    SYSTEM KEEP_FOR_HANDLER
.endif
.endm

.section .rodata.dream_start_windows,"a",@progbits
.balign 16
.globl dream_windows_begin
.hidden dream_windows_begin
dream_windows_begin:
.Lbegin:
.if LIBRARY
    cmp edx, THREAD_COMES_OR_GOES
    jae .Lnothing_to_do
    push rbx
    push rbp
    push rsi
    push rdi
    push r12
    push r13
    sub rsp, 40
    test edx, edx
    jz .Lunloaded
    cld
    mov r12, rsp
    READ_CPU_AND_NEEDS
    sub rdx, rsi
    mov rsp, r12
    sub rsp, 0x1840
    mov ecx, -12
    call .Lwrite
    mov rsp, r12
.if ARCHIVE
    or rcx, -1
    mov edx, 132
    SYSTEM END_PROCESS
    ud2
.else
    xor eax, eax
    jmp .Lloaded
.endif
.Lcpu_is_sufficient:
    FEATURES_IN_R13
    mov rsp, r12
    WORDS_OF_PROCESS rbp, rax
    lea rax, [rbp + FIRST_BLOCK]
    mov qword ptr [rax], rax
    mov qword ptr [rax + 80], rbp
    mov qword ptr [rax + 128], r13
    lea rcx, [rip + .Lstart_thread]
    mov qword ptr [rax + 104], rcx
    lea rcx, [rax + LIBRARY_IN_FIRST_BLOCK]
    mov qword ptr [rax + WORD_LIBRARY], rcx
    lea rcx, [rip + .Lrescue]
    mov qword ptr [rax + WORD_RESCUE], rcx
.if ARCHIVE
    lea rcx, [rip + .Lbegin]
    movsxd rax, dword ptr [rip + .Lown_part_of_threads]
    add rax, rcx
    movsxd rdx, dword ptr [rip + .Ltable_of_threads]
    sub rax, qword ptr [rcx + rdx]
    mov qword ptr [rbp + PLACE_AMONG_THOSE_OF_HOST], rax
    movsxd rax, dword ptr [rip + .Lindex_of_threads]
    mov eax, dword ptr [rcx + rax]
.else
    mov eax, dword ptr [rbp + INDEX_OF_BLOCKS]
.endif
    shl eax, 3
    mov qword ptr [rbp + PLACE_OF_BLOCK], rax
    mov ecx, 1
    lea rdx, [rip + .Lon_exception]
    SYSTEM ADD_HANDLER
    mov qword ptr [rbp + OWN_HANDLER], rax
.if ARCHIVE
    test rax, rax
    jnz .Lloaded
    ud2
.endif
    neg rax
    sbb eax, eax
    neg eax
.Lloaded:
    add rsp, 40
    pop r13
    pop r12
    pop rdi
    pop rsi
    pop rbp
    pop rbx
    ret
.Lunloaded:
    test r8, r8
    jnz .Lgone
    WORDS_OF_PROCESS rbp, rax
    mov rcx, qword ptr [rbp + ENDS_OF_THREADS]
    test rcx, rcx
    jz .Lno_threads_of_c
    mov rbx, qword ptr gs:[0x58]
    add rbx, qword ptr [rbp + PLACE_OF_BLOCK]
.if ARCHIVE
    mov rbx, qword ptr [rbx]
    add rbx, qword ptr [rbp + PLACE_AMONG_THOSE_OF_HOST]
.endif
    mov rsi, qword ptr [rbx]
    lea rax, [rbp + FIRST_BLOCK]
.if ARCHIVE
    sub rax, rbx
.endif
    mov qword ptr [rbx], rax
    dec ecx
    SYSTEM FREE_ENDS_OF_THREADS
    mov rax, qword ptr [rbp + UNLOADER]
    test rax, rax
    jz .Lno_seats
    call rax
.Lno_seats:
    mov qword ptr [rbx], rsi
.Lno_threads_of_c:
    mov rcx, qword ptr [rbp + OWN_HANDLER]
    test rcx, rcx
    jz .Lno_handler
    SYSTEM REMOVE_HANDLER
.Lno_handler:
    mov rbx, qword ptr [rbp + RESERVATIONS]
.Lnext_to_release:
    test rbx, rbx
    jz .Lgone
    mov rcx, qword ptr [rbp + rbx * 8 + RESERVATIONS]
    dec rbx
    test rcx, rcx
    jz .Lnext_to_release
    xor edx, edx
    mov r8d, RELEASE
    SYSTEM VIRTUAL_FREE
    jmp .Lnext_to_release
.Lgone:
    mov eax, 1
    jmp .Lloaded
.Lnothing_to_do:
    mov eax, 1
    ret
.else
    sub rsp, 40
    cld
    mov r12, rsp
    READ_CPU_AND_NEEDS
    sub rdx, rsi
    mov rsp, r12
    sub rsp, 0x1840
    mov ecx, -12
    call .Lwrite
    or rcx, -1
    mov edx, 132
    SYSTEM END_PROCESS
    ud2
.Lcpu_is_sufficient:
    FEATURES_IN_R13
    mov rsp, r12

    lea rax, [rip + .Lbegin]
    shr rax, 31
    jz .Lwithin_reach
    ud2
.Lwithin_reach:
    THREAD_BLOCK rbp
    mov qword ptr [rbp], rbp
    mov qword ptr [rbp + 128], r13
    lea rax, [rip + .Lbegin]
    movsxd rcx, dword ptr [rip + .Lwords_of_process]
    add rax, rcx
    mov qword ptr [rbp + 80], rax
    mov qword ptr [rax + FIRST_BLOCK + 80], rax
    mov qword ptr [rax + FIRST_BLOCK + 128], r13

    mov r12, qword ptr [rip + .Lscratch_size]
.Lreserve_scratch:
    xor ecx, ecx
    mov rdx, r12
    mov r8d, RESERVE
    mov r9d, READ_WRITE
    SYSTEM VIRTUAL_ALLOC
    test rax, rax
    jnz .Lscratch_reserved
    shr r12, 1
    jnz .Lreserve_scratch
    ud2
.Lscratch_reserved:
    mov rbx, rax
    mov qword ptr [rbp + 8], rax
    mov qword ptr [rbp + 88], rax
    mov rsi, r12
    shr rsi, 1
    add rsi, rax
    mov qword ptr [rbp + 24], rsi
    mov qword ptr [rbp + 32], rsi
    lea rcx, [rax + r12 - 4096]
    mov qword ptr [rbp + 16], rcx
    mov edx, 4096
    mov r8d, COMMIT
    mov r9d, NO_ACCESS
    SYSTEM VIRTUAL_ALLOC
    lea rcx, [rsi - 4096]
    mov edx, 4096
    mov r8d, COMMIT
    mov r9d, NO_ACCESS
    SYSTEM VIRTUAL_ALLOC
    mov rcx, rbx
    call .Lcommit_first
    mov rcx, rsi
    call .Lcommit_first
    lea rax, [rip + .Lstart_thread]
    mov qword ptr [rbp + 104], rax
    mov rcx, qword ptr [rbp + 80]
    mov qword ptr [rcx + FIRST_BLOCK + 104], rax
    PREPARE_STACK_OF_THREAD
    mov ecx, 1
    lea rdx, [rip + .Lon_exception]
    SYSTEM ADD_HANDLER

    lea rax, [rip + .Lbegin]
    movsxd rcx, dword ptr [rip + .Lentry]
    add rax, rcx
    xor edi, edi
    xor ebp, ebp
    call rax
    ud2

.Lcommit_first:
    sub rsp, 40
    mov edx, AT_ONCE
    mov r8d, COMMIT
    mov r9d, READ_WRITE
    SYSTEM VIRTUAL_ALLOC
    add rsp, 40
    ret
.endif

.Lstart_thread:
    push rbx
    push rbp
    push rsi
    push rdi
    push r12
    sub rsp, 48
    cld
    mov rbx, rcx
    THREAD_BLOCK rbp
    mov rdi, rbp
    mov rsi, qword ptr [rbx]
    mov ecx, BLOCK_WORDS
    rep movsq
    mov qword ptr [rbp], rbp
    PREPARE_STACK_OF_THREAD
    mov rdi, qword ptr [rbx + 16]
    call qword ptr [rbx + 8]
    vzeroupper
    xor eax, eax
    add rsp, 48
    pop r12
    pop rdi
    pop rsi
    pop rbp
    pop rbx
    ret

.Lon_exception:
.if LIBRARY
    mov rax, qword ptr [rcx]
    mov edx, dword ptr [rax]
    cmp edx, 0xc0000005
    je .Lbad_access
.Lnot_for_us:
    xor eax, eax
    ret
.Lrescue:
    push rbx
    push rbp
    push rsi
    push rdi
    push r12
    push r13
    push r14
    push r15
    sub rsp, ROOM_FOR_VECTORS
.irp n, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15
    vmovaps xmmword ptr [rsp + 16 * \n - 64], xmm\n
.endr
    lea rax, [rip + .Lrescued]
    mov qword ptr [rcx], rax
    mov qword ptr [rcx + 8], rsp
    call rdx
    xor eax, eax
.Lrescued:
.irp n, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15
    vmovaps xmm\n, xmmword ptr [rsp + 16 * \n - 64]
.endr
    add rsp, ROOM_FOR_VECTORS
    pop r15
    pop r14
    pop r13
    pop r12
    pop rdi
    pop rsi
    pop rbp
    pop rbx
    ret

.Lon_trap:
    test byte ptr [rsp - 0x1000], 0
    test byte ptr [rsp - 0x2000], 0
    test byte ptr [rsp - 0x3000], 0
    cld
    mov rbp, qword ptr [rsp]
    sub rbp, SIZE_OF_CALL
    and rsp, -16
    sub rsp, 0x2040
    lea r9, [rip + .Lbegin]
    movsxd rsi, dword ptr [rip + .Ltrap_table]
    add rsi, r9
    mov r8, rbp
    sub r8, r9
    FIND_TRAP
    lea rdi, [rsp + 64]
    jmp .Lknown_trap
.Lnot_a_known_trap:
    ud2

.Lbad_access:
    cmp dword ptr [rax + 24], 2
    jb .Lnot_for_us
    cmp dword ptr [rax + 32], IS_EXECUTED
    je .Lnot_for_us
    push rbx
    push rsi
    push rdi
    push r12
    sub rsp, 104
    mov rbx, qword ptr [rax + 40]
    mov rcx, rbx
    lea rdx, [rsp + 40]
    mov r8d, 48
    SYSTEM VIRTUAL_QUERY
    test rax, rax
    jz .Lof_others
    mov r12, qword ptr [rsp + 40 + 8]
    test r12, r12
    jz .Lof_others
    WORDS_OF_PROCESS rdx, rcx
    mov rcx, qword ptr [rdx + RESERVATIONS]
.Lnext_reservation:
    test rcx, rcx
    jz .Lof_others
    cmp qword ptr [rdx + rcx * 8 + RESERVATIONS], r12
    je .Lown_memory
    dec rcx
    jmp .Lnext_reservation
.Lown_memory:
    cmp dword ptr [rsp + 40 + 32], COMMIT
    jne .Lnot_there_already
    cmp dword ptr [rsp + 40 + 36], READ_WRITE
    je .Lgo_on
.Lnot_there_already:
    cmp dword ptr [rsp + 40 + 32], RESERVE
    jne .Lof_others
    mov rsi, qword ptr [rsp + 40]
    mov rdi, qword ptr [rsp + 40 + 24]
    add rdi, rsi
    lea rcx, [rsi - 1]
    lea rdx, [rsp + 40]
    mov r8d, 48
    SYSTEM VIRTUAL_QUERY
    mov edx, LEAST_AT_ONCE
    test rax, rax
    jz .Lcommit_step
    cmp qword ptr [rsp + 40 + 8], r12
    jne .Lcommit_step
    cmp dword ptr [rsp + 40 + 32], COMMIT
    jne .Lcommit_step
    mov rax, qword ptr [rsp + 40 + 24]
    cmp rdx, rax
    cmovb rdx, rax
    mov eax, AT_ONCE
    cmp rdx, rax
    cmova rdx, rax
    and rdx, -LEAST_AT_ONCE
.Lcommit_step:
    mov rcx, rbx
    and rcx, -LEAST_AT_ONCE
    add rdx, rcx
    cmp rcx, rsi
    cmovb rcx, rsi
    cmp rdx, rdi
    cmova rdx, rdi
    sub rdx, rcx
    mov r8d, COMMIT
    mov r9d, READ_WRITE
    SYSTEM VIRTUAL_ALLOC
    test rax, rax
    jz .Lof_others
.Lgo_on:
    or eax, -1
    jmp .Lleave_handler
.Lof_others:
    xor eax, eax
.Lleave_handler:
    add rsp, 104
    pop r12
    pop rdi
    pop rsi
    pop rbx
    ret
.else
    mov rax, qword ptr [rcx]
    mov edx, dword ptr [rax]
    cmp edx, 0xc00000fd
    je .Lends
    mov r8, qword ptr [rax + 16]
    lea r9, [rip + .Lbegin]
    sub r8, r9
    mov r9d, dword ptr [rip + .Ltext_size]
    cmp edx, 0xc0000005
    je .Lbad_access
    cmp edx, 0xc000001d
    je .Lbad_instruction
    cmp edx, 0xc0000094
    je .Lbad_instruction
    cmp edx, 0xc0000095
    je .Lbad_instruction
    cmp edx, 0xc0000006
    je .Lbad_instruction
.Lnot_for_us:
    xor eax, eax
    ret
.Lbad_instruction:
    cmp r8, r9
    jae .Lnot_for_us
.Lends:
    mov r14, rcx
    jmp .Lend_of_program

.Lbad_access:
    cmp dword ptr [rax + 32], IS_EXECUTED
    je .Lends
    push rbx
    push rsi
    push rdi
    push r14
    push r15
    sub rsp, 96
    mov r14, rcx
    mov rbx, qword ptr [rax + 40]
    mov rsi, r8
    mov rdi, r9
    mov rcx, rbx
    lea rdx, [rsp + 40]
    mov r8d, 48
    SYSTEM VIRTUAL_QUERY
    test rax, rax
    jz .Lnot_reserved
    cmp dword ptr [rsp + 40 + 32], COMMIT
    jne .Lnot_there_already
    cmp dword ptr [rsp + 40 + 36], READ_WRITE
    je .Lgo_on
.Lnot_there_already:
    cmp dword ptr [rsp + 40 + 32], RESERVE
    jne .Lnot_reserved
    cmp dword ptr [rsp + 40 + 16], READ_WRITE
    jne .Lnot_reserved
    mov rax, qword ptr gs:[0x30]
    mov rax, qword ptr [rax + 0x1478]
    cmp rax, qword ptr [rsp + 40 + 8]
    je .Lnot_reserved
    mov rcx, rbx
    and rcx, -AT_ONCE
    lea rdx, [rcx + AT_ONCE]
    mov rax, qword ptr [rsp + 40]
    mov r8, qword ptr [rsp + 40 + 24]
    add r8, rax
    cmp rcx, rax
    cmovb rcx, rax
    cmp rdx, r8
    cmova rdx, r8
    sub rdx, rcx
    mov r8d, COMMIT
    mov r9d, READ_WRITE
    SYSTEM VIRTUAL_ALLOC
    test rax, rax
    jz .Lno_memory
.Lgo_on:
    or eax, -1
.Lleave_handler:
    add rsp, 96
    pop r15
    pop r14
    pop rdi
    pop rsi
    pop rbx
    ret
.Lnot_reserved:
    THREAD_BLOCK rax
    mov rcx, rbx
    sub rcx, qword ptr [rax + 16]
    cmp rcx, 4096
    jb .Llong_text
    mov rcx, rbx
    sub rcx, qword ptr [rax + 32]
    cmp rcx, -4096
    jae .Llong_text
    cmp rsi, rdi
    jb .Lend_of_program
    xor eax, eax
    jmp .Lleave_handler
.Llong_text:
    lea r12, [rip + .Ltext_too_long]
    jmp .Lend_with_text
.Lno_memory:
    lea r12, [rip + .Lout_of_memory]
    jmp .Lend_with_text

.Lend_of_program:
    xor r12d, r12d
.Lend_with_text:
    and rsp, -16
    sub rsp, 0x2040
    mov rax, qword ptr [r14 + 8]
    mov rbp, qword ptr [rax + 0xf8]
    mov rax, qword ptr [r14]
    mov r13d, dword ptr [rax]
    lea rdi, [rsp + 64]
    lea rsi, [rip + .Lpanic_of_stack]
    cmp r13d, 0xc00000fd
    je .Lsay
    mov rsi, r12
    test rsi, rsi
    jnz .Lsay
    lea r8, [rip + .Lbegin]
    movsxd rsi, dword ptr [rip + .Ltrap_table]
    add rsi, r8
    neg r8
    add r8, rbp
    mov qword ptr [rsp + 48], r14
    FIND_TRAP
.endif
.Lknown_trap:
    push rax
    push rax
    THREAD_BLOCK rax
    cmp qword ptr [rax + 56], 1
    je .Lreason_written
    lea rsi, [rip + .Lpanic]
    call .Lput_text
    lea rsi, [rip + .Lreasons]
    lea ecx, [rbx - 1]
    call .Lput_nth_text
.Lreason_written:
    pop r9
    pop r9
    test r9d, r9d
    jz .Lpanic_done
    mov eax, 0x20746120
    stosd
    lea rsi, [rip + .Lbegin]
    movsxd rcx, dword ptr [rip + .Lfile_names]
    add rsi, rcx
    PUT_PLACE_OF_TRAP
.if LIBRARY == 0
    jmp .Lpanic_done
.Lsay:
    call .Lput_text
.endif
.Lpanic_done:
    mov ebx, 101
.Lfinish:
    mov al, 10
    stosb
    mov r12, rdi
    lea r15, [rsp + 64]
    mov r14, rsp
.if LIBRARY
    WORDS_OF_PROCESS rax, rcx
    cmp qword ptr [rax + TELLER], 0
    jne .Lno_pending_output
.endif
    THREAD_BLOCK rax
    mov rax, qword ptr [rax + 56]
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
    mov ecx, -11
    mov rbp, rsp
    and rsp, -16
    call .Lwrite
    mov rsp, rbp
    jmp .Lwrite_outputs
.Lno_pending_output:
    mov rsp, r14
.if LIBRARY
    WORDS_OF_PROCESS rax, rcx
    mov rax, qword ptr [rax + TELLER]
    test rax, rax
    jz .Lnobody_to_tell
    mov rcx, r15
    lea rdx, [r12 - 1]
    sub rdx, r15
    call rax
    test rax, rax
    jz .Lnobody_goes_on
    mov rsp, qword ptr [rax + 8]
    jmp qword ptr [rax]
.Lnobody_to_tell:
.endif
    mov rsi, r15
    mov rdx, r12
    sub rdx, rsi
    mov ecx, -12
    call .Lwrite
.Lnobody_goes_on:
    or rcx, -1
    mov edx, ebx
    SYSTEM END_PROCESS
    ud2

.if LIBRARY == 0
.Lnot_a_known_trap:
    mov r14, qword ptr [rsp + 48]
    mov ebx, r13d
    cmp r13d, 0xc000001d
    jne .Lunknown_exception
    cmp word ptr [rbp], 0x0b0f
    je .Lunknown_exception
    lea rsi, [rip + .Lold_cpu]
    call .Lput_text
    jmp .Lfinish
.Lunknown_exception:
    lea rsi, [rip + .Lfatal_exception]
    call .Lput_text
    mov edx, r13d
    mov ecx, 28
    call .Lhex_digit
    lea rsi, [rip + .Lat_pc]
    call .Lput_text
    mov rax, rbp
    call .Lput_hex
    cmp r13d, 0xc0000005
    jne .Lfinish
    lea rsi, [rip + .Lat_address]
    call .Lput_text
    mov rax, qword ptr [r14]
    mov rax, qword ptr [rax + 40]
    call .Lput_hex
    jmp .Lfinish
.endif

.Lwrite:
    push rbx
    push rdi
    push r13
    sub rsp, 48
    mov rdi, rdx
    SYSTEM STANDARD_FILE
    mov r13, rax
.Lwrite_rest:
    test rdi, rdi
    jz .Lall_written
    mov rcx, r13
    mov rdx, rsi
    mov r8d, 0x40000000
    cmp rdi, r8
    cmovb r8, rdi
    lea r9, [rsp + 40]
    mov dword ptr [r9], 0
    mov qword ptr [rsp + 32], 0
    SYSTEM WRITE_FILE
    mov ecx, dword ptr [rsp + 40]
    test eax, eax
    jz .Lall_written
    test ecx, ecx
    jz .Lall_written
    add rsi, rcx
    sub rdi, rcx
    jmp .Lwrite_rest
.Lall_written:
    add rsp, 48
    pop r13
    pop rdi
    pop rbx
    ret

    ROUTINES_FOR_TEXT

    TEXTS
    TEXTS_ABOUT_NEEDS
.if LIBRARY == 0
.Lpanic_of_stack:
    .asciz "panic: stack overflow"
.Lout_of_memory:
    .asciz "panic: out of memory"
.Lfatal_exception:
    .asciz "fatal: exception 0x"
.endif

.if LIBRARY
.balign 8
    jmp .Lon_trap
.endif
.balign 8
.globl dream_windows_params
.hidden dream_windows_params
dream_windows_params:
.Lscratch_size:
    .quad 0
.Ltext_size:
    .long 0
.Lentry:
    .long 0
.Ltrap_table:
    .long 0
.Lfile_names:
    .long 0
.Limports:
    .long 0
.Lwords_of_process:
    .long 0
.if ARCHIVE
.Lindex_of_threads:
    .long 0
.Ltable_of_threads:
    .long 0
.Lown_part_of_threads:
    .long 0
.endif
.Lneeds:
.globl dream_windows_end
.hidden dream_windows_end
dream_windows_end:
.text
