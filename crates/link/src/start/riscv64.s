.option push
.option arch, rv64gc
.option norelax
.p2align 4
.globl dream_start_begin
dream_start_begin:
.set GLOBAL_POINTER, 0
.set THREAD_BLOCK, 4
.set SIGNAL_STACK, 8
.set ENTRY, 12
.set TEXT_SIZE, 16
.set TRAP_TABLE, 20
.set FILE_NAMES, 24
.set IMPORTS, 28
.set SCRATCH_SIZE, 32

.set CALL_OPEN, 56
.set CALL_CLOSE, 57
.set CALL_READ, 63
.set CALL_WRITE, 64
.set CALL_EXIT, 94
.set CALL_CLOCK, 113
.set CALL_SEND_SIGNAL, 131
.set CALL_SIGALTSTACK, 132
.set CALL_SIGACTION, 134
.set CALL_GETRLIMIT, 163
.set CALL_PROCESS, 172
.set CALL_THREAD, 178
.set CALL_CLONE, 220
.set CALL_MMAP, 222
.set CALL_MPROTECT, 226
.set CALL_PROBE, 258

.set SIGNAL_OF_A_REFUSED_CALL, 31
.set SIGNAL_CODE, 8
.set REFUSED_BY_A_FILTER, 1
.set NO_SUCH_CALL, -38
.set FAULT_ADDRESS, 16
.set SAVED_PC, 176
.set SAVED_SP, 192
.set RESULT_OF_THE_CALL, 256
.set SAVED_THREAD, 392

.set WORD_SCRATCH, 8
.set WORD_SCRATCH_LIMIT, 16
.set WORD_STACK_LIMIT, 40
.set WORD_OTHER_SCRATCH, 24
.set WORD_PENDING, 56
.set WORD_ENTRY_STACK, 80
.set WORD_SCRATCH_START, 88
.set WORD_OTHER_SCRATCH_START, 32
.set WORD_THREAD_STARTER, 104
.set WORD_FEATURES, 128
.set WORD_PAGE, 1752
.set WORD_PATIENCE, 1760
.set PAGE_SIZE, 6
.set KEY_OF_FEATURES, 4
.set KEY_OF_TICKS, 8
.set PATIENCE_IS_A_SECOND_BY, 10000
.set USUAL_PATIENCE, 1000
.set NANOSECONDS_OF_PATIENCE, 100000
.set TIME_OF_MEASUREMENT, 20000
.set ACTION, 0x08000004
.set IS_ATTACHED, 8
.set TELLER, 128
.set NAMES_LIBRARIES, 152
.set WORD_LIBRARY, 1304
.set WORD_RESCUE, 1312
.set GUARD, 0x10000
.set ROOM_FOR_FACTS, 8192

.macro CONSTANT register, value
    lui \register, (\value + 0x800) >> 12
    addi \register, \register, ((\value) & 0xfff) - (((\value) & 0x800) << 1)
.endm

.macro FIND_THREAD_SLOT register, label
\label:
    .insn u 0x17, \register, 0
    .insn i 0x03, 3, \register, 0(\register)
.endm

Lstart:
.if FORM == 2
    j Lattach
.else
    lla s7, Lstart
    lla s8, Lparams
    lw t0, GLOBAL_POINTER(s8)
    add gp, s7, t0
.if FORM == 1
    mv a5, a0
    ld a1, 0(sp)
    addi a2, sp, 8
    mv a6, sp
    li a3, 0
    li a4, 0
    li s0, 0
    li ra, 0
    lla a0, Lmain
    lw t0, IMPORTS(s8)
    add t0, s7, t0
    ld t0, 0(t0)
    jalr t0
    unimp
Lmain:
    lla s7, Lstart
    lla s8, Lparams
    addi s2, a1, -8
.else
    mv s2, sp
.endif
    lw s11, THREAD_BLOCK(s8)
    add s11, s7, s11
    sd s11, 0(s11)
.if FORM == 1
    mv a0, s11
    jal Lset_thread
.endif
    ld t0, 0(s2)
    slli t0, t0, 3
    add t0, t0, s2
    addi t0, t0, 16
Lnext_variable:
    ld t1, 0(t0)
    addi t0, t0, 8
    bnez t1, Lnext_variable
    li t3, PAGE_SIZE
Lnext_auxiliary:
    ld t1, 0(t0)
    ld t2, 8(t0)
    addi t0, t0, 16
    beqz t1, Lauxiliaries_read
    bne t1, t3, Lnext_auxiliary
    sd t2, WORD_PAGE(s11)
    j Lnext_auxiliary
Lauxiliaries_read:
    jal Lask_the_machine

    addi sp, sp, -48
    li a0, 3
    mv a1, sp
    li a7, CALL_GETRLIMIT
    ecall
    ld s4, 0(sp)
    li t0, 0x40000000
    bltu s4, t0, Lstack_is_short
    mv s4, t0
Lstack_is_short:
    sub t1, s2, s4
    li t2, GUARD
    add t1, t1, t2
    sd t1, WORD_STACK_LIMIT(s11)
    li t0, 0x20000
    bgeu s4, t0, Lstack_measured
    mv s4, t0
Lstack_measured:
    li t1, -1
    sd t1, 0(sp)
    li a0, 9
    mv a1, sp
    li a7, CALL_GETRLIMIT
    ecall
    ld t1, 0(sp)
    ld s3, SCRATCH_SIZE(s8)
    srli t2, t1, 62
    bnez t2, Lreserve_scratch
    srli s4, t1, 4
    bltu s3, s4, Lreserve_whole_pages
    mv s3, s4
    j Lreserve_whole_pages
Lreserve_scratch:
    li a0, 0
    mv a1, s3
    li a2, 3
    CONSTANT a3, 0x4022
    li a4, -1
    li a5, 0
    li a7, CALL_MMAP
    ecall
    li t0, -4096
    bltu a0, t0, Lscratch_reserved
    srli s3, s3, 1
    bltu s3, s4, Lreserve_whole_pages
    mv s3, s4
Lreserve_whole_pages:
    li t0, -0x20000
    and s3, s3, t0
    bnez s3, Lreserve_scratch
    unimp
Lscratch_reserved:
    sd a0, WORD_SCRATCH(s11)
    sd a0, WORD_SCRATCH_START(s11)
    srli t0, s3, 1
    add t0, a0, t0
    sd t0, WORD_OTHER_SCRATCH(s11)
    sd t0, WORD_OTHER_SCRATCH_START(s11)
    add a0, a0, s3
    li a1, GUARD
    sub a0, a0, a1
    sd a0, WORD_SCRATCH_LIMIT(s11)
    sd s2, WORD_ENTRY_STACK(s11)
.if FORM == 0
    lla t0, Lclone_thread
.else
    lla t0, Lin_pthread
.endif
    sd t0, WORD_THREAD_STARTER(s11)
    li a2, 0
    li a7, CALL_MPROTECT
    ecall
    ld a0, WORD_OTHER_SCRATCH_START(s11)
    li a1, GUARD
    sub a0, a0, a1
    li a2, 0
    li a7, CALL_MPROTECT
    ecall

    lw t0, SIGNAL_STACK(s8)
    add t0, s7, t0
    li t1, 0x10000
    sd t0, 0(sp)
    sd zero, 8(sp)
    sd t1, 16(sp)
    mv a0, sp
    li a1, 0
    li a7, CALL_SIGALTSTACK
    ecall

    lla t0, Lon_signal
    CONSTANT t1, ACTION
    sd t0, 0(sp)
    sd t1, 8(sp)
    sd zero, 16(sp)
    lla s3, Lsignals
Lnext_signal:
    lbu a0, 0(s3)
    addi s3, s3, 1
    beqz a0, Lsignals_handled
    mv a1, sp
    li a2, 0
    li a3, 8
    li a7, CALL_SIGACTION
    ecall
    j Lnext_signal
Lsignals_handled:
.if FORM == 0
    lla t0, Lon_refused_call
    sd t0, 0(sp)
    li a0, SIGNAL_OF_A_REFUSED_CALL
    mv a1, sp
    li a2, 0
    li a3, 8
    li a7, CALL_SIGACTION
    ecall
.endif
    addi sp, sp, 48

    lw t0, ENTRY(s8)
    add t0, s7, t0
    mv a0, s2
    li s10, 0
    li s0, 0
    li ra, 0
    jalr t0
    unimp
.endif

.if FORM != 0
Lattach:
    addi sp, sp, -32
    sd ra, 24(sp)
    sd s2, 16(sp)
    sd s3, 8(sp)
    mv s2, a0
    jal Lset_thread
    lw t1, 8(t0)
    sd t1, 0(sp)
    li s3, 1
    beqz s2, Lremember
    jal Lask_the_machine
    lla t0, Lin_pthread
    sd t0, WORD_THREAD_STARTER(s2)
    lla t1, Lstart
    lla t0, Lparams
    lw t0, THREAD_BLOCK(t0)
    add t1, t1, t0
.if FORM == 1
    ld t0, WORD_ENTRY_STACK(t1)
    sd t0, WORD_ENTRY_STACK(s2)
.else
    sd t1, WORD_LIBRARY(s2)
    lla t0, Lrescue
    sd t0, WORD_RESCUE(s2)
    addi t0, t1, IS_ATTACHED
    amoswap.d.aqrl s3, s3, (t0)
.endif
Lattached:
    ld t0, 0(sp)
    or a0, s3, t0
    ld ra, 24(sp)
    ld s2, 16(sp)
    ld s3, 8(sp)
    addi sp, sp, 32
    ret
.if FORM == 2
Lrescue:
    addi sp, sp, -208
    sd ra, 0(sp)
    sd s0, 8(sp)
    sd s1, 16(sp)
    sd s2, 24(sp)
    sd s3, 32(sp)
    sd s4, 40(sp)
    sd s5, 48(sp)
    sd s6, 56(sp)
    sd s7, 64(sp)
    sd s8, 72(sp)
    sd s9, 80(sp)
    sd s10, 88(sp)
    sd s11, 96(sp)
    fsd fs0, 104(sp)
    fsd fs1, 112(sp)
    fsd fs2, 120(sp)
    fsd fs3, 128(sp)
    fsd fs4, 136(sp)
    fsd fs5, 144(sp)
    fsd fs6, 152(sp)
    fsd fs7, 160(sp)
    fsd fs8, 168(sp)
    fsd fs9, 176(sp)
    fsd fs10, 184(sp)
    fsd fs11, 192(sp)
    lla t0, Lrescued
    sd t0, 0(a0)
    sd sp, 8(a0)
    jalr a1
    li a0, 0
Lrescued:
    ld ra, 0(sp)
    ld s0, 8(sp)
    ld s1, 16(sp)
    ld s2, 24(sp)
    ld s3, 32(sp)
    ld s4, 40(sp)
    ld s5, 48(sp)
    ld s6, 56(sp)
    ld s7, 64(sp)
    ld s8, 72(sp)
    ld s9, 80(sp)
    ld s10, 88(sp)
    ld s11, 96(sp)
    fld fs0, 104(sp)
    fld fs1, 112(sp)
    fld fs2, 120(sp)
    fld fs3, 128(sp)
    fld fs4, 136(sp)
    fld fs5, 144(sp)
    fld fs6, 152(sp)
    fld fs7, 160(sp)
    fld fs8, 168(sp)
    fld fs9, 176(sp)
    fld fs10, 184(sp)
    fld fs11, 192(sp)
    addi sp, sp, 208
    ret
.endif
Lremember:
    li t1, 2
    sw t1, 8(t0)
    j Lattached

Lset_thread:
    FIND_THREAD_SLOT t0, Lslot_to_set
    add t0, t0, tp
    sd a0, 0(t0)
    mv s11, a0
    ret
.endif

Lask_the_machine:
    addi sp, sp, -128
    sd ra, 0(sp)
    sd s2, 8(sp)
    sd s3, 16(sp)
    sd s4, 24(sp)
    sd s5, 32(sp)
    sd s6, 40(sp)
    sd s9, 48(sp)
    li t0, KEY_OF_FEATURES
    sd t0, 64(sp)
    sd zero, 72(sp)
    li t0, KEY_OF_TICKS
    sd t0, 80(sp)
    sd zero, 88(sp)
    addi a0, sp, 64
    li a1, 2
    li a2, 0
    li a3, 0
    li a4, 0
    li a7, CALL_PROBE
    ecall
    ld s2, 72(sp)
    ld t0, 88(sp)
    CONSTANT t1, PATIENCE_IS_A_SECOND_BY
    divu t0, t0, t1
    bnez t0, Lpatience_known
    li t0, USUAL_PATIENCE
    li a7, CALL_CLOCK
    addi a1, sp, 64
    li a0, 1
    ecall
    bnez a0, Lpatience_known
    rdtime t2
    ld t3, 64(sp)
    ld t4, 72(sp)
    CONSTANT t5, 1000000000
Lmeasure_ticks:
    li a0, 1
    ecall
    rdtime t0
    ld t1, 64(sp)
    ld t6, 72(sp)
    sub t1, t1, t3
    mul t1, t1, t5
    add t1, t1, t6
    sub t1, t1, t4
    CONSTANT t6, TIME_OF_MEASUREMENT
    bltu t1, t6, Lmeasure_ticks
    CONSTANT t6, NANOSECONDS_OF_PATIENCE
    sub t0, t0, t2
    mul t0, t0, t6
    divu t0, t0, t1
Lpatience_known:
    sd t0, WORD_PATIENCE(s11)
    addi sp, sp, -1024
    mv s9, sp
    li s3, 0
    li s5, -1
    lla a1, Lneeds
Lnext_text_of_needs:
    lbu t0, 0(a1)
    addi a1, a1, 1
    bnez t0, Lnext_text_of_needs
    lbu t0, 0(a1)
    li t1, 255
    beq t0, t1, Lneeds_checked
    lbu t0, 1(a1)
    addi a1, a1, 2
    srl t0, s2, t0
    andi t0, t0, 1
    bnez t0, Lnext_text_of_needs
    mv s4, a1
    jal Lis_listed
    lbu t0, -1(s4)
    sll a0, a0, t0
    or s2, s2, a0
    mv a1, s4
    bnez a0, Lnext_text_of_needs
    lla a1, Lalso_needs
    addi s3, s3, 1
    li t0, 1
    bne s3, t0, Lbefore_name
    lla a1, Lcompiled_for
    jal Lput_text
    lla a1, Lneeds
    jal Lput_text
    lla a1, Land_needs
Lbefore_name:
    jal Lput_text
    mv a1, s4
    jal Lput_text
    mv a1, s4
    j Lnext_text_of_needs
Lneeds_checked:
    bnez s3, Lcpu_is_not_sufficient
    sd s2, WORD_FEATURES(s11)
    addi sp, sp, 1024
    ld ra, 0(sp)
    ld s2, 8(sp)
    ld s3, 16(sp)
    ld s4, 24(sp)
    ld s5, 32(sp)
    ld s6, 40(sp)
    ld s9, 48(sp)
    addi sp, sp, 128
    ret
Lcpu_is_not_sufficient:
    lla a1, Lmissing_here
    jal Lput_text
    li a0, 2
    mv a1, sp
    sub a2, s9, a1
    li a7, CALL_WRITE
    ecall
    li a0, 132
    li a7, CALL_EXIT
    ecall
    unimp

Lis_listed:
    li t0, -ROOM_FOR_FACTS
    add sp, sp, t0
    li a0, -100
    lla a1, Lfacts
    li a2, 0
    li a3, 0
    li a7, CALL_OPEN
    ecall
    mv t3, a0
    mv t4, sp
    CONSTANT t5, ROOM_FOR_FACTS - 1
    add t5, t5, sp
    bltz t3, Lfacts_read
Lread_facts:
    sub a2, t5, t4
    beqz a2, Lclose_facts
    mv a0, t3
    mv a1, t4
    li a7, CALL_READ
    ecall
    blez a0, Lclose_facts
    add t4, t4, a0
    j Lread_facts
Lclose_facts:
    mv a0, t3
    li a7, CALL_CLOSE
    ecall
Lfacts_read:
    sb zero, 0(t4)
    mv t3, sp
    li a0, 0
Lnext_fact:
    bgeu t3, t4, Lfact_found
    lbu t0, 0(t3)
    addi t3, t3, 1
    li t1, 95
    bne t0, t1, Lnext_fact
    mv t5, t3
    mv t6, s4
Lnext_letter:
    lbu t0, 0(t6)
    beqz t0, Lname_ends
    ori t0, t0, 32
    lbu t1, 0(t5)
    addi t6, t6, 1
    addi t5, t5, 1
    beq t0, t1, Lnext_letter
    j Lnext_fact
Lname_ends:
    lbu t1, 0(t5)
    li t0, 95
    beq t1, t0, Lfact_holds
    li t0, 32
    bgtu t1, t0, Lnext_fact
Lfact_holds:
    li a0, 1
Lfact_found:
    li t0, ROOM_FOR_FACTS
    add sp, sp, t0
    ret

Lin_pthread:
    addi sp, sp, -32
    sd ra, 24(sp)
    sd s10, 16(sp)
    sd s11, 8(sp)
.if FORM == 0
    ld s11, 0(a0)
.else
    mv t1, a0
    ld a0, 0(a0)
    jal Lset_thread
    mv a0, t1
.endif
    ld t0, 8(a0)
    ld a0, 16(a0)
    li s10, 0
    jalr t0
    ld ra, 24(sp)
    ld s10, 16(sp)
    ld s11, 8(sp)
    addi sp, sp, 32
    li a0, 0
    ret

.if FORM == 0
Lclone_thread:
    ld a1, 0(a0)
    ld t1, 8(a0)
    ld a4, 16(a0)
    li a2, 0
    li a3, 0
    CONSTANT a0, 0x250f00
    li a7, CALL_CLONE
    ecall
    beqz a0, Lin_clone
    ret
Lin_clone:
    ld t0, 0(sp)
    ld a0, 8(sp)
    addi sp, sp, 16
    mv s11, t1
    li s10, 0
    li s0, 0
    li ra, 0
    jalr t0
    unimp

Lon_refused_call:
    lw t0, SIGNAL_CODE(a1)
    li t1, REFUSED_BY_A_FILTER
    bne t0, t1, Lon_signal
    li t0, NO_SUCH_CALL
    sd t0, RESULT_OF_THE_CALL(a2)
    ret
.endif

.if FORM == 2
Lon_trap:
    li t0, 0x1000
    sub t1, sp, t0
    lb zero, 0(t1)
    sub t1, t1, t0
    lb zero, 0(t1)
    sub t1, t1, t0
    lb zero, 0(t1)
    sub t1, t1, t0
    lb zero, 0(t1)
    addi s5, ra, -8
    mv s6, sp
    lla s7, Lstart
    lla s8, Lparams
.else
Lon_signal:
    mv s2, a0
    lla s7, Lstart
    lla s8, Lparams
    ld s3, FAULT_ADDRESS(a1)
    ld s6, SAVED_SP(a2)
    ld s5, SAVED_PC(a2)
.endif
.if FORM == 0
    ld s11, SAVED_THREAD(a2)
.else
    FIND_THREAD_SLOT t0, Lslot_to_read
    add t0, t0, tp
    ld s11, 0(t0)
.endif
.if FORM == 2
    li t0, 0x3000
    sub s9, s6, t0
.else
    li t0, 0x2000
    sub sp, sp, t0
    mv s9, sp
.endif
    sub t4, s5, s7
    lw t0, TEXT_SIZE(s8)
    bltu t4, t0, Lin_the_text
.if FORM == 0
    beq s3, s5, Lnot_a_known_trap
    li s11, 0
.endif
    j Lnot_a_known_trap
Lin_the_text:
    lw a1, TRAP_TABLE(s8)
    add a1, s7, a1
Lnext_function:
    lw a3, 0(a1)
    addi a1, a1, 4
    li t0, -1
    beq a3, t0, Lnot_a_known_trap
    li a4, 0
    li a5, 0
Lnext_entry:
    jal Lread_varint
    andi a6, a0, 15
    srliw a0, a0, 4
    beqz a6, Lnext_function
    li t0, 15
    bne a6, t0, Ltrap_entry
    mv a4, a0
    j Lnext_entry
Ltrap_entry:
    addw a3, a3, a0
    jal Lread_varint
    andi t2, a0, 1
    neg t2, t2
    srliw t1, a0, 1
    xor t1, t1, t2
    addw a5, a5, t1
    jal Lread_varint
    bne a3, t4, Lnext_entry

    mv s4, a0
.if FORM == 2
    mv sp, s9
.endif
.if FORM != 0
    beqz s11, Lreason_missing
.endif
    ld t0, WORD_PENDING(s11)
    li t1, 1
    beq t0, t1, Lreason_written
Lreason_missing:
    lla a1, Lpanic
    jal Lput_text
    lla a1, Lreasons
    addi a2, a6, -1
    jal Lput_nth_text
Lreason_written:
    beqz s4, Lpanic_done
    lla a1, Lat
    jal Lput_text
    lw a1, FILE_NAMES(s8)
    add a1, s7, a1
    mv a2, a4
    jal Lput_nth_text
    li t0, 58
    sb t0, 0(s9)
    addi s9, s9, 1
    mv a0, a5
    jal Lput_decimal
    li t0, 58
    sb t0, 0(s9)
    addi s9, s9, 1
    mv a0, s4
    jal Lput_decimal
Lpanic_done:
    li s2, 101
Lfinish:
    li t0, 10
    sb t0, 0(s9)
    addi s9, s9, 1
    mv s3, sp
.if FORM == 2
    lw t0, THREAD_BLOCK(s8)
    add t0, s7, t0
    ld t0, TELLER(t0)
    bnez t0, Lno_pending_output
.endif
    beqz s11, Lno_pending_output
    ld t0, WORD_PENDING(s11)
    li t2, 1
Lnext_output:
    bleu t0, t2, Lwrite_outputs
    ld t1, 8(t0)
    ld t0, 0(t0)
    addi sp, sp, -16
    sd t1, 0(sp)
    j Lnext_output
Lwrite_outputs:
    beq sp, s3, Lno_pending_output
    ld t0, 0(sp)
    addi sp, sp, 16
    ld a1, 0(t0)
    ld a2, 8(t0)
    li a0, 1
    li a7, CALL_WRITE
    ecall
    j Lwrite_outputs
Lno_pending_output:
.if FORM == 2
    lw t0, THREAD_BLOCK(s8)
    add t0, s7, t0
    ld t0, TELLER(t0)
    beqz t0, Lnobody_to_tell
    mv a0, s3
    sub a1, s9, s3
    addi a1, a1, -1
    jalr t0
    beqz a0, Lnobody_goes_on
    ld t0, 0(a0)
    ld sp, 8(a0)
    jr t0
Lnobody_to_tell:
.endif
    li a0, 2
    mv a1, s3
    sub a2, s9, s3
    li a7, CALL_WRITE
    ecall
Lnobody_goes_on:
.if FORM == 2
    li a7, CALL_PROCESS
    ecall
    mv s3, a0
    li a7, CALL_THREAD
    ecall
    mv a1, a0
    mv a0, s3
    li a2, 6
    li a7, CALL_SEND_SIGNAL
    ecall
.endif
    mv a0, s2
    li a7, CALL_EXIT
    ecall
    unimp

Lnot_a_known_trap:
.if FORM == 2
    unimp
.else
    li t0, 11
    beq s2, t0, Lmemory_fault
    li t0, 7
    bne s2, t0, Lnot_stack_overflow
Lmemory_fault:
    beq s3, s5, Lnot_stack_overflow
    sub t0, s3, s6
    li t1, 0x100000
    add t0, t0, t1
    slli t1, t1, 1
    bleu t0, t1, Loverflowed
    beqz s11, Lnot_stack_overflow
    li t2, GUARD
    ld t0, WORD_SCRATCH_LIMIT(s11)
    sub t0, s3, t0
    bltu t0, t2, Llong_text
    ld t0, WORD_OTHER_SCRATCH_START(s11)
    sub t0, t0, t2
    sub t0, s3, t0
    bltu t0, t2, Llong_text
    j Lnot_stack_overflow
Loverflowed:
    lla a1, Lstack_overflow
    jal Lput_text
    j Lpanic_done
Llong_text:
    lla a1, Ltext_too_long
    jal Lput_text
    j Lpanic_done
Lnot_stack_overflow:
    lla a1, Lfatal
    jal Lput_text
    mv a0, s2
    jal Lput_decimal
    lla a1, Lat_pc
    jal Lput_text
    mv a0, s5
    jal Lput_hex
.if FORM == 1
    lw t0, THREAD_BLOCK(s8)
    add t0, s7, t0
    ld t0, NAMES_LIBRARIES(t0)
    beqz t0, Llibrary_is_named
    addi sp, sp, -32
    sd s2, 0(sp)
    sd s3, 8(sp)
    sd s8, 16(sp)
    sd s11, 24(sp)
    mv a0, s5
    mv a1, s9
    jalr t0
    mv s9, a0
    ld s2, 0(sp)
    ld s3, 8(sp)
    ld s8, 16(sp)
    ld s11, 24(sp)
    addi sp, sp, 32
Llibrary_is_named:
.endif
    lla a1, Lat_address
    jal Lput_text
    mv a0, s3
    jal Lput_hex
    addi s2, s2, 128
    j Lfinish
.endif

Lread_varint:
    li a0, 0
    li t2, 0
Lvarint_byte:
    lbu t0, 0(a1)
    addi a1, a1, 1
    andi t1, t0, 127
    sllw t1, t1, t2
    or a0, a0, t1
    addi t2, t2, 7
    andi t0, t0, 128
    bnez t0, Lvarint_byte
    ret

Lput_nth_text:
    beqz a2, Lput_text
Lskip_text:
    lbu t0, 0(a1)
    addi a1, a1, 1
    bnez t0, Lskip_text
    addi a2, a2, -1
    j Lput_nth_text
Lput_text:
    lbu t0, 0(a1)
    addi a1, a1, 1
    beqz t0, Lreturn
    sb t0, 0(s9)
    addi s9, s9, 1
    j Lput_text
Lreturn:
    ret

Lput_decimal:
    addi sp, sp, -32
    addi t1, sp, 32
    li t2, 10
Lnext_digit:
    remuw t0, a0, t2
    divuw a0, a0, t2
    addi t0, t0, 48
    addi t1, t1, -1
    sb t0, 0(t1)
    bnez a0, Lnext_digit
    addi t2, sp, 32
Lcopy_digit:
    lbu t0, 0(t1)
    addi t1, t1, 1
    sb t0, 0(s9)
    addi s9, s9, 1
    bne t1, t2, Lcopy_digit
    addi sp, sp, 32
    ret

.if FORM != 2
Lput_hex:
    li t2, 60
Lhex_digit:
    srl t0, a0, t2
    andi t0, t0, 15
    li t1, 10
    bltu t0, t1, Lis_a_digit
    addi t0, t0, 39
Lis_a_digit:
    addi t0, t0, 48
    sb t0, 0(s9)
    addi s9, s9, 1
    addi t2, t2, -4
    bgez t2, Lhex_digit
    ret
.endif

Lsignals:
    .byte 4, 5, 7, 8, 11, 0
Lfacts:
    .asciz "/proc/cpuinfo"
Lcompiled_for:
    .asciz "fatal: this program was compiled for "
Land_needs:
    .asciz " and needs "
Lalso_needs:
    .asciz ", "
Lmissing_here:
    .asciz ", which this CPU does not have\n"
Lpanic:
    .asciz "panic: "
Lat:
    .asciz " at "
Lstack_overflow:
    .asciz "panic: stack overflow"
Ltext_too_long:
    .asciz "panic: out of memory: a text is longer than the room for texts"
Lfatal:
    .asciz "fatal: signal "
Lat_pc:
    .asciz " at pc 0x"
Lat_address:
    .asciz ", address 0x"
Lreasons:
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
.balign 8, 0
.if FORM == 2
    j Lon_trap
.balign 8, 0
.endif
Lparams:
    .word 0
    .word 0
    .word 0
    .word 0
    .word 0
    .word 0
    .word 0
    .word 0
    .quad 0
Lneeds:
    .zero 96
Lend:
.globl dream_start_sizes
dream_start_sizes:
    .word Lend - Lstart
    .word Lend - Lparams
.if FORM != 0
    .word Lattach - Lstart
    .word Lslot_to_set - Lstart
    .word Lslot_to_read - Lstart
.endif
.option pop
