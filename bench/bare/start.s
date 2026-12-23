.section .note.pvh,"a",@note
.long 4, 4, 18
.asciz "Xen"
.long begin
.section .text.start,"ax",@progbits
.code32
.globl begin
begin:
    cli
    mov $stack_top, %esp
    mov $zeroed_from, %edi
    mov $zeroed_to, %ecx
    sub %edi, %ecx
    xor %eax, %eax
    rep stosb
    mov $level3, %eax
    or $3, %eax
    mov %eax, level4
    mov $level2, %eax
    or $3, %eax
    mov $level3, %edi
    mov $4, %ecx
1:  mov %eax, (%edi)
    add $4096, %eax
    add $8, %edi
    loop 1b
    mov $0x83, %eax
    mov $level2, %edi
    mov $2048, %ecx
2:  mov %eax, (%edi)
    add $0x200000, %eax
    add $8, %edi
    loop 2b
    mov $level4, %eax
    mov %eax, %cr3
    mov $0x6a0, %eax
    mov %eax, %cr4
    mov $0xc0000080, %ecx
    rdmsr
    or $0x100, %eax
    wrmsr
    mov $0x80010033, %eax
    mov %eax, %cr0
    lgdt segments_at
    ljmp $8, $inside
.code64
inside:
    xor %eax, %eax
    mov %eax, %ds
    mov %eax, %es
    mov %eax, %ss
    mov $stack_top, %rsp
    call kernel
3:  cli
    hlt
    jmp 3b
.globl tick_entry
tick_entry:
    push %rax
    push %rcx
    push %rdx
    push %rsi
    push %rdi
    push %r8
    push %r9
    push %r10
    push %r11
    cld
    call tick
    pop %r11
    pop %r10
    pop %r9
    pop %r8
    pop %rdi
    pop %rsi
    pop %rdx
    pop %rcx
    pop %rax
    iretq
.section .rodata
.balign 8
segments:
    .quad 0, 0x00af9b000000ffff
segments_at:
    .word 15
    .quad segments
.section .bss
.balign 4096
level4: .skip 4096
level3: .skip 4096
level2: .skip 16384
    .skip 65536
stack_top:
.section .note.GNU-stack,"",@progbits
