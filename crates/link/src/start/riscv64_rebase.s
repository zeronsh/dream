.option push
.option arch, rv64gc
.option norelax
.set RELR, 4
.set RELR_END, 8
.set RELA_END, 12
.set FIXED, 16
.set FIXED_SIZE, 20
.set START, 24
.set WORDS_OF_BITS, 63
.set CALL_MPROTECT, 226
.set READ, 1
.set WRITE, 2
.ifndef HOSTED
.set HOSTED, 0
.endif

.macro PROTECT how
    lwu a0, FIXED(s0)
    add a0, a0, s1
    lwu a1, FIXED_SIZE(s0)
    li a2, \how
    li a7, CALL_MPROTECT
    ecall
.endm

.p2align 4
.globl dream_rebase_begin
.globl dream_rebase_end
dream_rebase_begin:
Lbegin:
.if HOSTED
    mv s3, a0
.endif
    lla s0, Lparams
    lla s1, Lbegin
    lwu t0, 0(s0)
    sub s1, s1, t0
.if HOSTED
    PROTECT READ | WRITE
.endif
    lwu a1, RELR(s0)
    add a1, a1, s1
    lwu a2, RELR_END(s0)
    add a2, a2, s1
Lnext:
    bgeu a1, a2, Lsingle
    ld a3, 0(a1)
    addi a1, a1, 8
    andi t0, a3, 1
    bnez t0, Lbits
    add a4, s1, a3
    ld a5, 0(a4)
    add a5, a5, s1
    sd a5, 0(a4)
    addi a4, a4, 8
    j Lnext
Lbits:
    mv a6, a4
Lnext_bit:
    srli a3, a3, 1
    beqz a3, Lno_more_bits
    andi t0, a3, 1
    beqz t0, Lnot_this
    ld a5, 0(a6)
    add a5, a5, s1
    sd a5, 0(a6)
Lnot_this:
    addi a6, a6, 8
    j Lnext_bit
Lno_more_bits:
    addi a4, a4, WORDS_OF_BITS * 8
    j Lnext
Lsingle:
    lwu a2, RELA_END(s0)
    add a2, a2, s1
Lnext_single:
    bgeu a1, a2, Ldone
    ld a3, 0(a1)
    ld a5, 16(a1)
    add a5, a5, s1
    add a3, a3, s1
    sd a5, 0(a3)
    addi a1, a1, 24
    j Lnext_single
Ldone:
    lwu s2, START(s0)
    add s2, s2, s1
    PROTECT READ
.if HOSTED
    mv a0, s3
.endif
    jr s2
.balign 4, 0
Lparams:
    .zero 28
dream_rebase_end:
.option pop
