.ifndef BSD
.set BSD, 0
.endif
.macro ASK linux, bsd
.if BSD
    mov eax, \bsd
    syscall
    jnc 9f
    neg rax
9:
.else
    mov eax, \linux
    syscall
.endif
.endm

.macro READ_CPU_AND_NEEDS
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
.endm

.macro FEATURES_IN_R13
    mov r13d, dword ptr [rsp]
    mov eax, dword ptr [rsp + 4]
    mov ecx, dword ptr [rsp + 8]
    and eax, 0x20000000
    and ecx, 0xdfffffff
    mov edx, dword ptr [rsp + 24]
    not edx
    test dl, 0xe6
    jz .Lwide_registers_saved
    and ecx, 0xffffa7bd
.Lwide_registers_saved:
    or eax, ecx
    shl rax, 32
    or r13, rax
.endm

.macro FIND_TRAP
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
.endm

.macro PUT_PLACE_OF_TRAP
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
.endm

.macro ROUTINES_FOR_TEXT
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
.endm

.macro TEXTS_ABOUT_NEEDS
.Lcompiled_for:
    .asciz "fatal: this program was compiled for "
.Land_needs:
    .asciz " and needs "
.Lalso_needs:
    .asciz ", "
.Lmissing_here:
    .asciz ", which this CPU does not have\n"
.endm

.macro TEXTS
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

.endm
