.set RELR, 4
.set RELA_END, 12
.set FIXED, 16
.set START, 24
.set WORDS_OF_BITS, 63
.set CALL_MPROTECT, 226
.set READ, 1
.set LARGEST_PAGE, 0x10000
.set SMALLEST_PAGE, 0x1000
.set WRITE, 2
.ifndef HOSTED
.set HOSTED, 0
.endif

.macro PROTECT how
    ldp w12, w13, [x9, #FIXED]
    add x12, x12, x10
    add x13, x13, x12
    mov x14, #LARGEST_PAGE
    mov x2, #\how
    mov x8, #CALL_MPROTECT
1:
    neg x0, x14
    and x0, x12, x0
    sub x1, x13, x0
    svc #0
    cbz x0, 2f
    lsr x14, x14, #2
    cmp x14, #SMALLEST_PAGE
    b.hs 1b
2:
.endm

.p2align 4
.globl dream_rebase_begin
.globl dream_rebase_end
dream_rebase_begin:
Lbegin:
.if HOSTED
    mov x15, x0
.endif
    adr x9, Lparams
    adr x10, Lbegin
    ldr w1, [x9]
    sub x10, x10, x1
.if HOSTED
    PROTECT (READ | WRITE)
.endif
    ldp w1, w2, [x9, #RELR]
    add x1, x1, x10
    add x2, x2, x10
Lnext:
    cmp x1, x2
    b.hs Lsingle
    ldr x3, [x1], #8
    tbnz x3, #0, Lbits
    add x4, x10, x3
    ldr x5, [x4]
    add x5, x5, x10
    str x5, [x4], #8
    b Lnext
Lbits:
    mov x6, x4
Lnext_bit:
    lsr x3, x3, #1
    cbz x3, Lno_more_bits
    tbz x3, #0, Lnot_this
    ldr x5, [x6]
    add x5, x5, x10
    str x5, [x6]
Lnot_this:
    add x6, x6, #8
    b Lnext_bit
Lno_more_bits:
    add x4, x4, #WORDS_OF_BITS * 8
    b Lnext
Lsingle:
    ldr w2, [x9, #RELA_END]
    add x2, x2, x10
Lnext_single:
    cmp x1, x2
    b.hs Ldone
    ldp x3, x4, [x1], #16
    ldr x5, [x1], #8
    add x5, x5, x10
    str x5, [x10, x3]
    b Lnext_single
Ldone:
    ldr w11, [x9, #START]
    add x11, x11, x10
    PROTECT READ
.if HOSTED
    mov x0, x15
.endif
    br x11
Lparams:
    .zero 28
dream_rebase_end:
