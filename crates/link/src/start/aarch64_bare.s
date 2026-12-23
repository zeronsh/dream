.section .rodata.dream_bare,"a",@progbits
.p2align 11
.globl dream_bare_begin
.hidden dream_bare_begin
.set DATA_END, 40
.set IMAGE_END, 48
.set BLOCK, 56
.set TABLES, 64
.set STACK_TOP, 88
.set STACK_OF_INTERRUPTS, 104
.set STACK_OF_FAULTS, 120
.set ENTRY, 144
.set WORD_PAGE, 1752
.set WORD_PATIENCE, 1760
.set WORD_HANDLERS, 2024
.set WORD_GIVEN, 1872
.set ENTRIES, 2048
.set PATIENCE_IS_A_SECOND_BY, 10000
.set MAPPED_GIGABYTES, 8
.set USUAL_MEMORY, 0xf01
.set MEMORY_OF_DEVICES, 0xc05
.set LINE_OF_CACHE, 64
dream_bare_begin:
Lbegin:
    b Lstart
    .long 0
    .quad 0
    .quad 0
    .quad 2
    .quad 0
    .quad 0
    .quad 0
    .ascii "ARM\x64"
    .long 0
Lstart:
    msr daifset, #15
    mov x20, x0
    mrs x9, mpidr_el1
    and x9, x9, #0xffffff
    cbnz x9, Lhalt
    mrs x9, currentel
    cmp x9, #8
    b.lo Lin_kernel
    b.hi Lhalt
    mov x9, #0x80000000
    msr hcr_el2, x9
    mrs x9, cnthctl_el2
    orr x9, x9, #3
    msr cnthctl_el2, x9
    msr cntvoff_el2, xzr
    mov x9, #0x33ff
    msr cptr_el2, x9
    msr vttbr_el2, xzr
    mrs x9, midr_el1
    msr vpidr_el2, x9
    mrs x9, mpidr_el1
    msr vmpidr_el2, x9
    mov x9, #0x0800
    movk x9, #0x30d0, lsl #16
    msr sctlr_el1, x9
    mov x9, #0x3c5
    msr spsr_el2, x9
    adr x9, Lin_kernel
    msr elr_el2, x9
    eret
Lin_kernel:
    adr x19, Llayout
    mov x9, #0x300000
    msr cpacr_el1, x9
    isb
    ldp x9, x10, [x19, #DATA_END]
Lnext_zeros:
    stp xzr, xzr, [x9], #16
    cmp x9, x10
    b.lo Lnext_zeros
    ldr x9, [x19, #DATA_END]
Lnext_line:
    dc ivac, x9
    add x9, x9, #LINE_OF_CACHE
    cmp x9, x10
    b.lo Lnext_line

    ldr x9, [x19, #TABLES]
    lsr x10, x19, #30
    mov x11, #0
    mov x12, #MEMORY_OF_DEVICES
    movk x12, #0x60, lsl #48
    mov x13, #USUAL_MEMORY
Lnext_gigabyte:
    cmp x11, x10
    csel x14, x13, x12, eq
    orr x14, x14, x11, lsl #30
    str x14, [x9, x11, lsl #3]
    add x11, x11, #1
    cmp x11, #MAPPED_GIGABYTES
    b.ne Lnext_gigabyte
    msr ttbr0_el1, x9
    mov x9, #0x04ff
    movk x9, #0x44, lsl #16
    msr mair_el1, x9
    mrs x9, id_aa64mmfr0_el1
    and x9, x9, #7
    lsl x9, x9, #32
    mov x10, #0x3519
    movk x10, #0x80, lsl #16
    orr x9, x9, x10
    msr tcr_el1, x9
    tlbi vmalle1
    ic iallu
    dsb sy
    isb
    mov x9, #0x1805
    movk x9, #0x30d0, lsl #16
    msr sctlr_el1, x9
    isb

    adr x9, Lvectors
    msr vbar_el1, x9
    msr spsel, #1
    ldr x9, [x19, #STACK_OF_INTERRUPTS]
    mov sp, x9
    msr spsel, #0
    ldr x9, [x19, #STACK_TOP]
    mov sp, x9
    ldr x27, [x19, #BLOCK]
    str x27, [x27]
    str x20, [x27, #WORD_GIVEN]
    mov x9, #4096
    str x9, [x27, #WORD_PAGE]
    mrs x9, cntfrq_el0
    mov w10, #PATIENCE_IS_A_SECOND_BY
    udiv x9, x9, x10
    str x9, [x27, #WORD_PATIENCE]
    mov x0, x19
    mov x28, #0
    mov x29, #0
    mov x30, #0
    ldr x9, [x19, #ENTRY]
    blr x9
Lhalt:
    msr daifset, #15
    wfi
    b Lhalt

.macro VECTOR line, breaks_handler
.p2align 7
.if \breaks_handler
    adr x16, Llayout
    ldr x16, [x16, #STACK_OF_FAULTS]
    mov sp, x16
.endif
    stp x16, x17, [sp, #-16]!
    ldr x16, [x27, #WORD_HANDLERS]
    ldr x16, [x16, #ENTRIES + \line * 8]
    br x16
.endm
.p2align 3
.globl dream_bare_params
.hidden dream_bare_params
dream_bare_params:
Llayout:
    .zero 200
.p2align 11
Lvectors:
    VECTOR 0, 0
    VECTOR 1, 0
    VECTOR 2, 0
    VECTOR 3, 0
    VECTOR 0, 1
    VECTOR 1, 1
    VECTOR 2, 1
    VECTOR 3, 1
.globl dream_bare_end
.hidden dream_bare_end
dream_bare_end:
.text
