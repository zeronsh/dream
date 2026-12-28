.p2align 4
.globl _dream_start_begin
.globl dream_start_begin
_dream_start_begin:
dream_start_begin:
.ifndef LINUX
.set LINUX, 0
.endif
.ifndef ANDROID
.set ANDROID, 0
.endif
.ifndef BSD
.set BSD, 0
.endif
.set MACOS, 0
.set THREAD_BLOCK, 4
.set SIGNAL_STACK, 8
.set ENTRY, 12
.set TEXT_SIZE, 16
.set TRAP_TABLE, 20
.set FILE_NAMES, 24
.set IMPORTS, 28
.set SCRATCH_SIZE, 32

.set CALL_MMAP, 0
.set CALL_MPROTECT, 1
.set CALL_GETRLIMIT, 2
.set CALL_SIGALTSTACK, 3
.set CALL_SIGACTION, 4
.set SIGNAL_OF_A_REFUSED_CALL, 31
.set SIGNAL_CODE, 8
.set REFUSED_BY_A_FILTER, 1
.set NO_SUCH_CALL, -38
.set RESULT_OF_THE_CALL, 184
.set CALL_WRITE, 5
.set CALL_EXIT, 6
.set CALL_KEY_CREATE, 7
.set CALL_SET_SPECIFIC, 8
.set CALL_KEY_DELETE, 9
.set CALL_ABORT, 10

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
.set WORD_PATIENCE, 1760
.set WORD_PAGE, 1752
.set PAGE_SIZE, 6
.set FEATURES, 16 + 9 * BSD
.set MORE_FEATURES, 26
.set PATIENCE_IS_A_SECOND_BY, 10000
.set ACTION_OF_LINUX, 0x08000004
.set ACTION_OF_FREEBSD, 0x41
.set SLOT_ALWAYS_EMPTY, 48
.set IS_ATTACHED, 8
.set TELLER, 128
.set NAMES_LIBRARIES, 152
.set WORD_LIBRARY, 1304
.set WORD_RESCUE, 1312

.set SAVED_X27, 216
.set SAVED_SP, 248
.set SAVED_PC, 256

.set ATTACH_FRAME, 32 + 16 * LINUX

.macro FIND_THREAD_SLOT register, label
\label:
    .inst 0x90000000 | \register
    .inst 0xf9400000 | \register << 5 | \register
.endm

Lstart:
.if FORM == 2
    b Lattach
.else
.if FORM == 1 && ANDROID
    mov x0, sp
    mov x1, #0
    mov x29, #0
    mov x30, #0
    adr x2, Lmain
    adr x3, Lnothing_to_run
    adr x9, Lparams
    ldrsw x9, [x9, #IMPORTS]
    adr x16, Lstart
    ldr x16, [x16, x9]
    blr x16
    brk #0xd004
Lmain:
.elseif FORM == 1 && BSD
    mov x3, x2
    mov x9, x0
    ldr x0, [x9]
    add x1, x9, #8
    add x2, x1, x0, lsl #3
    add x2, x2, #8
    mov x29, #0
    mov x30, #0
    adr x4, Lmain
.elseif FORM == 1 && LINUX
    mov x5, x0
    ldr x1, [sp]
    add x2, sp, #8
    mov x6, sp
    mov x3, #0
    mov x4, #0
    mov x29, #0
    mov x30, #0
    adr x0, Lmain
.endif
.if FORM == 1 && LINUX && !ANDROID
    adr x9, Lparams
    ldrsw x9, [x9, #IMPORTS]
    adr x16, Lstart
    ldr x16, [x16, x9]
    blr x16
    brk #0xd004
Lmain:
.endif
    adr x25, Lstart
    adr x26, Lparams
    ldr w24, [x26, #MACOS]
    sub x19, x1, #8
.if FORM == 0 && BSD
    mov x19, x0
.elseif FORM == 0
    mov x9, sp
    cmp w24, #0
    csel x19, x19, x9, ne
.endif
    ldrsw x27, [x26, #THREAD_BLOCK]
    add x27, x25, x27
    str x27, [x27]
.if FORM == 1
    mov x0, x27
    bl Lset_thread
.endif
.if FORM == 0 || LINUX
    cbnz w24, Lcpu_is_sufficient

    ldr x9, [x19]
    add x9, x19, x9, lsl #3
    add x9, x9, #16
Lnext_variable:
    ldr x10, [x9], #8
    cbnz x10, Lnext_variable
    mov x11, #0
Lnext_auxiliary:
    ldp x10, x12, [x9], #16
    cbz x10, Lfeatures_known
    cmp x10, #FEATURES
    b.eq Lfirst_features
    cmp x10, #PAGE_SIZE
    b.eq Lsize_of_pages
    cmp x10, #MORE_FEATURES
    b.ne Lnext_auxiliary
    bfi x11, x12, #32, #32
    b Lnext_auxiliary
Lsize_of_pages:
    str x12, [x27, #WORD_PAGE]
    b Lnext_auxiliary
Lfirst_features:
    bfxil x11, x12, #0, #32
    b Lnext_auxiliary
Lfeatures_known:
    str x11, [x27, #WORD_FEATURES]
    bl Lcheck_needs
    bl Lset_patience
Lcpu_is_sufficient:
.endif

    sub sp, sp, #48
    mov w0, #3
    mov x1, sp
    mov w9, #CALL_GETRLIMIT
    bl Lsystem
    ldr x21, [sp]
    mov x10, #0x40000000
    cmp x21, x10
    csel x21, x21, x10, lo
    sub x9, x19, x21
    add x9, x9, #16, lsl #12
    str x9, [x27, #WORD_STACK_LIMIT]
    mov x10, #0x20000
    cmp x21, x10
    csel x21, x21, x10, hs
    mov x9, #-1
    str x9, [sp]
    mov w0, #9 + BSD
    mov w9, #5
    cmp w24, #0
    csel w0, w9, w0, ne
    mov x1, sp
    mov w9, #CALL_GETRLIMIT
    bl Lsystem
    ldr x9, [sp]
    ldr x20, [x26, #SCRATCH_SIZE]
    lsr x10, x9, #62
    cbnz x10, Lreserve_scratch
    lsr x21, x9, #4
    cmp x20, x21
    csel x20, x20, x21, lo
    b Lreserve_whole_pages
Lreserve_scratch:
    mov x0, #0
    mov x1, x20
    mov w2, #3
    mov w3, #0x1042
.if BSD
    mov w9, #0x1002
.else
    mov w9, #0x4022
.endif
    cmp w24, #0
    csel w3, w3, w9, ne
    mov x4, #-1
    mov x5, #0
    mov w9, #CALL_MMAP
    bl Lsystem
    cmn x0, #4096
    b.lo Lscratch_reserved
Lreserve_less:
    lsr x20, x20, #1
    cmp x20, x21
    csel x20, x20, x21, lo
Lreserve_whole_pages:
    and x20, x20, #0xfffffffffffe0000
    cbnz x20, Lreserve_scratch
    brk #0xd008
Lscratch_reserved:
    str x0, [x27, #WORD_SCRATCH]
    str x0, [x27, #WORD_SCRATCH_START]
    add x9, x0, x20, lsr #1
    str x9, [x27, #WORD_OTHER_SCRATCH]
    str x9, [x27, #WORD_OTHER_SCRATCH_START]
    add x0, x0, x20
    sub x0, x0, #16, lsl #12
    str x0, [x27, #WORD_SCRATCH_LIMIT]
    str x19, [x27, #WORD_ENTRY_STACK]
    adr x9, Lin_pthread
.if FORM == 0 || !LINUX
    adr x10, Lclone_thread
    cmp w24, #0
    csel x9, x9, x10, ne
.endif
    str x9, [x27, #WORD_THREAD_STARTER]
    mov x1, #0x10000
    mov w2, #0
    mov w9, #CALL_MPROTECT
    bl Lsystem
    ldr x0, [x27, #WORD_OTHER_SCRATCH_START]
    sub x0, x0, #16, lsl #12
    mov x1, #0x10000
    mov w2, #0
    mov w9, #CALL_MPROTECT
    bl Lsystem

    ldrsw x9, [x26, #SIGNAL_STACK]
    add x9, x25, x9
    mov x10, #0x10000
    stp x9, x10, [sp]
    str xzr, [sp, #16]
.if !BSD
    cbnz w24, Lsignal_stack_described
    stp xzr, x10, [sp, #8]
Lsignal_stack_described:
.endif
    mov x0, sp
    mov x1, #0
    mov w9, #CALL_SIGALTSTACK
    bl Lsystem

    adr x9, Lon_signal
    stp x9, xzr, [sp]
    stp xzr, xzr, [sp, #16]
.if BSD
    adr x20, Lsignals_of_macos
    mov w10, #ACTION_OF_FREEBSD
    str w10, [sp, #8]
.else
    adr x20, Lsignals_of_linux
    cbnz w24, Lhandler_of_macos
    movz w10, #0x0800, lsl #16
    orr w10, w10, #4
    str x10, [sp, #8]
    b Lnext_signal
Lhandler_of_macos:
    adr x20, Lsignals_of_macos
    mov w10, #0x41
    str w10, [sp, #12]
.endif
Lnext_signal:
    ldrb w0, [x20], #1
    cbz w0, Lsignals_handled
    mov x1, sp
    mov x2, #0
    mov x3, #8
    mov w9, #CALL_SIGACTION
    bl Lsystem
    b Lnext_signal
Lsignals_handled:
.if FORM == 0 && !BSD
    cbnz w24, Lno_calls_are_refused
    adr x9, Lon_refused_call
    str x9, [sp]
    mov w0, #SIGNAL_OF_A_REFUSED_CALL
    mov x1, sp
    mov x2, #0
    mov x3, #8
    mov w9, #CALL_SIGACTION
    bl Lsystem
Lno_calls_are_refused:
.endif
    add sp, sp, #48

    ldrsw x9, [x26, #ENTRY]
    add x9, x25, x9
    mov x0, x19
    mov x28, #0
    mov x29, #0
    mov x30, #0
    blr x9
    brk #0xd004
.endif

.if FORM != 0
Lattach:
    stp x29, x30, [sp, #-ATTACH_FRAME]!
    stp x19, x20, [sp, #16]
    mov x29, sp
    mov x19, x0
    bl Lset_thread
    mov w20, #1
.if LINUX
    ldr w10, [x9, #8]
    str w10, [sp, #32]
    mov w10, #2
    cbz x19, Lremember
.else
    cbz x19, Lattached
.endif
.if LINUX
    ldr x11, [x19, #WORD_FEATURES]
    bl Lcheck_needs
    bl Lset_patience
.endif
    adr x9, Lin_pthread
    str x9, [x19, #WORD_THREAD_STARTER]
    adr x10, Lstart
    adr x9, Lparams
    ldrsw x9, [x9, #THREAD_BLOCK]
    add x10, x10, x9
.if FORM == 1
    ldr x9, [x10, #WORD_ENTRY_STACK]
    str x9, [x19, #WORD_ENTRY_STACK]
.else
    str x10, [x19, #WORD_LIBRARY]
    adr x9, Lrescue
    str x9, [x19, #WORD_RESCUE]
    add x9, x10, #IS_ATTACHED
.if LINUX
Lattach_first:
    ldaxr x10, [x9]
    stlxr w11, x20, [x9]
    cbnz w11, Lattach_first
    mov x20, x10
.else
    swpal x20, x20, [x9]
.endif
.endif
Lattached:
    mov w0, w20
.if LINUX
    ldr w9, [sp, #32]
    orr w0, w0, w9
.endif
    ldp x19, x20, [sp, #16]
    ldp x29, x30, [sp], #ATTACH_FRAME
    ret
.if FORM == 2
Lrescue:
    stp x29, x30, [sp, #-160]!
    stp x19, x20, [sp, #16]
    stp x21, x22, [sp, #32]
    stp x23, x24, [sp, #48]
    stp x25, x26, [sp, #64]
    stp x27, x28, [sp, #80]
    stp d8, d9, [sp, #96]
    stp d10, d11, [sp, #112]
    stp d12, d13, [sp, #128]
    stp d14, d15, [sp, #144]
    mov x29, sp
    adr x9, Lrescued
    mov x10, sp
    stp x9, x10, [x0]
    blr x1
    mov x0, #0
Lrescued:
    ldp x19, x20, [sp, #16]
    ldp x21, x22, [sp, #32]
    ldp x23, x24, [sp, #48]
    ldp x25, x26, [sp, #64]
    ldp x27, x28, [sp, #80]
    ldp d8, d9, [sp, #96]
    ldp d10, d11, [sp, #112]
    ldp d12, d13, [sp, #128]
    ldp d14, d15, [sp, #144]
    ldp x29, x30, [sp], #160
    ret
.endif
.if LINUX
Lremember:
    str w10, [x9, #8]
    b Lattached
.endif

Lset_thread:
.if FORM == 2 && ANDROID
    stp x29, x30, [sp, #-32]!
    str x0, [sp, #16]
    bl Lplace_of_thread
    ldr x27, [sp, #16]
    str x27, [x0]
    mov x9, x0
    ldp x29, x30, [sp], #32
    ret
Lplace_of_thread:
    str x30, [sp, #-16]!
    adr x0, Lstart
    adr x9, Lthread_slot
    ldrsw x9, [x9]
    add x0, x0, x9
    ldr x9, [x0]
    blr x9
    mrs x9, tpidr_el0
    add x0, x9, x0
    ldr x30, [sp], #16
    ret
Lset_abort_message:
    adr x16, Lparams
    ldrsw x17, [x16, #IMPORTS]
    adr x16, Lstart
    ldr x16, [x16, x17]
    br x16
.elseif LINUX
    mrs x9, tpidr_el0
    FIND_THREAD_SLOT 10, Lslot_to_set
    add x9, x9, x10
    str x0, [x9]
    mov x27, x0
    ret
.else
    stp x29, x30, [sp, #-48]!
    stp x19, x20, [sp, #16]
    mov x29, sp
    mov x19, x0
    adr x20, Lstart
    adr x9, Lthread_slot
    ldrsw x9, [x9]
    add x20, x20, x9
Lread_key:
    ldar x0, [x20]
    cmp x0, #SLOT_ALWAYS_EMPTY
    b.ne Lkey_is_known
    add x0, sp, #32
    mov x1, #0
    mov w9, #CALL_KEY_CREATE
    bl Lsystem
    cbnz w0, Lno_key
    ldr x0, [sp, #32]
    lsl x9, x0, #3
    mov x10, #SLOT_ALWAYS_EMPTY
    casal x10, x9, [x20]
    cmp x10, #SLOT_ALWAYS_EMPTY
    b.eq Lread_key
    mov w9, #CALL_KEY_DELETE
    bl Lsystem
    b Lread_key
Lkey_is_known:
    lsr x0, x0, #3
    mov x1, x19
    mov w9, #CALL_SET_SPECIFIC
    bl Lsystem
    cbnz w0, Lno_key
    mrs x9, tpidrro_el0
    and x9, x9, #0xfffffffffffffff8
    ldr x10, [x20]
    ldr x9, [x9, x10]
    cmp x9, x19
    b.ne Lno_key
    mov x27, x19
    ldp x19, x20, [sp, #16]
    ldp x29, x30, [sp], #48
    ret
Lno_key:
    brk #0xd004
.endif
.endif

.if FORM == 0 || LINUX
Lset_patience:
    mrs x9, cntfrq_el0
    mov w10, #PATIENCE_IS_A_SECOND_BY
    udiv x9, x9, x10
    str x9, [x27, #WORD_PATIENCE]
    ret

Lcheck_needs:
    stp x28, x30, [sp, #-16]!
    sub sp, sp, #512
    mov x28, sp
    mov w12, #0
    adr x14, Lneeds
    mov x1, x14
Lnext_text_of_needs:
    ldrb w9, [x1], #1
    cbnz w9, Lnext_text_of_needs
    ldrb w9, [x1]
    cmp w9, #255
    b.eq Lneeds_checked
    ldrb w9, [x1, #1]
    add x1, x1, #2
    lsr x9, x11, x9
    tbnz w9, #0, Lnext_text_of_needs
    mov x13, x1
    adr x1, Lalso_needs
    add w12, w12, #1
    cmp w12, #1
    b.ne Lbefore_name
    adr x1, Lcompiled_for
    bl Lput_text
    mov x1, x14
    bl Lput_text
    adr x1, Land_needs
Lbefore_name:
    bl Lput_text
    mov x1, x13
    bl Lput_text
    mov x1, x13
    b Lnext_text_of_needs
Lneeds_checked:
    cbnz w12, Lcpu_is_not_sufficient
    add sp, sp, #512
    ldp x28, x30, [sp], #16
    ret
Lcpu_is_not_sufficient:
    adr x1, Lmissing_here
    bl Lput_text
    mov w0, #2
    mov x1, sp
    sub x2, x28, x1
    mov w9, #CALL_WRITE
    bl Lsystem
    mov w0, #132
    mov w9, #CALL_EXIT
    bl Lsystem
    brk #0xd004
.endif

Lsystem:
    adr x16, Lparams
    ldr w17, [x16, #MACOS]
    cbz w17, Lsystem_of_linux
    ldrsw x17, [x16, #IMPORTS]
    adr x16, Lstart
    add x16, x16, x17
    ldr x16, [x16, w9, uxtw #3]
    br x16
Lsystem_of_linux:
    adr x16, Lnumbers
    ldrh w8, [x16, w9, uxtw #1]
    svc #0
.if BSD
    csneg x0, x0, x0, lo
.endif
    ret

Lin_pthread:
    stp x29, x30, [sp, #-32]!
    stp x27, x28, [sp, #16]
    mov x29, sp
.if FORM == 0
    ldr x27, [x0]
.else
    mov x28, x0
    ldr x0, [x0]
    bl Lset_thread
    mov x0, x28
.endif
    ldp x9, x0, [x0, #8]
    mov x28, #0
    blr x9
.if FORM != 0 && !LINUX
    mov x0, #0
    bl Lset_thread
.endif
    ldp x27, x28, [sp, #16]
    ldp x29, x30, [sp], #32
    mov x0, #0
    ret

Lclone_thread:
.if BSD
    ldp x10, x11, [x0]
    sub sp, sp, #112
    adr x9, Lin_clone
    stp x9, x10, [sp]
    mov x12, #4096
    sub x9, x10, x12
    stp x9, x12, [sp, #16]
    stp x11, xzr, [sp, #32]
    stp xzr, xzr, [sp, #48]
    stp xzr, xzr, [sp, #64]
    stp xzr, xzr, [sp, #80]
    stp xzr, xzr, [sp, #96]
    mov x0, sp
    mov x1, #104
    mov w8, #455
    svc #0
    csneg x0, x0, x0, lo
    add sp, sp, #112
    cbnz x0, Lno_thread
    mov x0, #1
Lno_thread:
    ret
Lin_clone:
    mov sp, x0
    ldp x9, x0, [sp], #16
    mrs x27, tpidr_el0
.else
    ldp x1, x6, [x0]
    mov x3, #0
    ldr x4, [x0, #16]
    mov x2, #0
    mov w0, #0x0f00
    movk w0, #0x25, lsl #16
    mov w8, #220
    svc #0
    cbz x0, Lin_clone
    ret
Lin_clone:
    ldp x9, x0, [sp], #16
    mov x27, x6
.endif
    mov x28, #0
    mov x29, #0
    mov x30, #0
    blr x9
    brk #0xd004

.if FORM == 0 && !BSD
Lon_refused_call:
    ldr w9, [x1, #SIGNAL_CODE]
    cmp w9, #REFUSED_BY_A_FILTER
    b.ne Lon_signal
    mov x9, #NO_SUCH_CALL
    str x9, [x2, #RESULT_OF_THE_CALL]
    ret
.endif

.if FORM == 2
Lon_trap:
    sub x9, sp, #1, lsl #12
    ldr xzr, [x9]
    sub x9, sp, #2, lsl #12
    ldr xzr, [x9]
    sub x9, sp, #3, lsl #12
    ldr xzr, [x9]
    sub x9, sp, #4, lsl #12
    ldr xzr, [x9]
    sub x22, x30, #4
    mov x23, sp
    adr x25, Lstart
    adr x26, Lparams
.else
Lon_signal:
    mov w19, w0
    adr x25, Lstart
    adr x26, Lparams
    ldr w24, [x26, #MACOS]
.if BSD
    ldr x20, [x1, #24]
    add x21, x2, #16
.else
    ldr x20, [x2, #176]
    add x21, x2, #184
.endif
    cbz w24, Lcontext_found
    ldr x21, [x2, #48]
    ldr x20, [x21], #16
Lcontext_found:
.endif
.if FORM == 0
    ldr x27, [x21, #SAVED_X27]
.else
.if FORM == 2 && ANDROID
    bl Lplace_of_thread
    mov x27, x0
    mov x9, #0
.elseif LINUX
    FIND_THREAD_SLOT 9, Lslot_to_read
    mrs x27, tpidr_el0
.else
    adr x9, Lthread_slot
    ldrsw x9, [x9]
    ldr x9, [x25, x9]
    mrs x27, tpidrro_el0
    and x27, x27, #0xfffffffffffffff8
.endif
    ldr x27, [x27, x9]
.endif
.if FORM == 2
    sub x28, x23, #0x3, lsl #12
.else
    ldr x23, [x21, #SAVED_SP]
    ldr x22, [x21, #SAVED_PC]
    sub sp, sp, #0x2000
    mov x28, sp
.endif
    sub x10, x22, x25
    ldr w9, [x26, #TEXT_SIZE]
    cmp x10, x9
.if FORM == 0
    ccmp x20, x22, #4, hs
    csel x27, x27, xzr, eq
    cmp x10, x9
.endif
    b.hs Lnot_a_known_trap
    ldrsw x1, [x26, #TRAP_TABLE]
    add x1, x25, x1
Lnext_function:
    ldr w3, [x1], #4
    cmn w3, #1
    b.eq Lnot_a_known_trap
    mov w4, #0
    mov w5, #0
Lnext_entry:
    bl Lread_varint
    and w6, w0, #15
    lsr w0, w0, #4
    cbz w6, Lnext_function
    cmp w6, #15
    b.ne Ltrap_entry
    mov w4, w0
    b Lnext_entry
Ltrap_entry:
    add w3, w3, w0
    bl Lread_varint
    and w8, w0, #1
    neg w8, w8
    eor w7, w8, w0, lsr #1
    add w5, w5, w7
    bl Lread_varint
    cmp w3, w10
    b.ne Lnext_entry

    mov w11, w0
.if FORM == 2
    mov sp, x28
.endif
.if FORM != 0
    cbz x27, Lreason_missing
.endif
    ldr x9, [x27, #WORD_PENDING]
    cmp x9, #1
    b.eq Lreason_written
.if FORM != 0
Lreason_missing:
.endif
    adr x1, Lpanic
    bl Lput_text
    adr x1, Lreasons
    sub w2, w6, #1
    bl Lput_nth_text
Lreason_written:
    cbz w11, Lpanic_done
    adr x1, Lat
    bl Lput_text
    ldrsw x1, [x26, #FILE_NAMES]
    add x1, x25, x1
    mov w2, w4
    bl Lput_nth_text
    mov w9, #58
    strb w9, [x28], #1
    mov w0, w5
    bl Lput_decimal
    mov w9, #58
    strb w9, [x28], #1
    mov w0, w11
    bl Lput_decimal
Lpanic_done:
    mov w19, #101
Lfinish:
    mov w9, #10
    strb w9, [x28], #1
    mov x20, sp
    mov x21, sp
.if FORM == 2
    ldrsw x9, [x26, #THREAD_BLOCK]
    add x9, x25, x9
    ldr x9, [x9, #TELLER]
    cbnz x9, Lno_pending_output
.endif
    cbz x27, Lno_pending_output
    ldr x9, [x27, #WORD_PENDING]
Lnext_output:
    cmp x9, #1
    b.ls Lwrite_outputs
    ldp x9, x10, [x9]
    str x10, [sp, #-16]!
    b Lnext_output
Lwrite_outputs:
    mov x9, sp
    cmp x9, x21
    b.eq Lno_pending_output
    ldr x9, [sp], #16
    ldp x1, x2, [x9]
    mov w0, #1
    mov w9, #CALL_WRITE
    bl Lsystem
    b Lwrite_outputs
Lno_pending_output:
.if FORM == 2
    ldrsw x9, [x26, #THREAD_BLOCK]
    add x9, x25, x9
    ldr x9, [x9, #TELLER]
    cbz x9, Lnobody_to_tell
    mov x0, x20
    sub x1, x28, x20
    sub x1, x1, #1
    blr x9
    cbz x0, Lleave
    ldp x9, x10, [x0]
    mov sp, x10
    br x9
Lnobody_to_tell:
.endif
    mov w0, #2
    mov x1, x20
    sub x2, x28, x20
    mov w9, #CALL_WRITE
    bl Lsystem
Lleave:
.if FORM == 2 && ANDROID
    ldrb w0, [x20]
    cmp w0, #' '
    b.eq Lhas_last_words
    strb wzr, [x28, #-1]
    mov x0, x20
    bl Lset_abort_message
Lhas_last_words:
.endif
.if FORM == 2 && BSD
    str xzr, [sp, #-16]!
    mov x0, sp
    mov w8, #432
    svc #0
    ldr x0, [sp], #16
    mov w1, #6
    mov w8, #433
    svc #0
    mov w0, w19
    mov w9, #CALL_EXIT
.elseif FORM == 2 && LINUX
    mov w8, #172
    svc #0
    mov w20, w0
    mov w8, #178
    svc #0
    mov w1, w0
    mov w0, w20
    mov w2, #6
    mov w8, #131
    svc #0
    mov w0, w19
    mov w9, #CALL_EXIT
.elseif FORM == 2
    mov w9, #CALL_ABORT
.else
    mov w0, w19
    mov w9, #CALL_EXIT
.endif
    bl Lsystem
    brk #0xd004

Lnot_a_known_trap:
.if FORM == 2
    brk #0xd004
.else
    cmp w19, #11
    b.eq Lmemory_fault
    mov w9, #10
    mov w10, #7 + 3 * BSD
    cmp w24, #0
    csel w9, w9, w10, ne
    cmp w19, w9
    b.ne Lnot_stack_overflow
Lmemory_fault:
    cmp x20, x22
    b.eq Lnot_stack_overflow
    sub x9, x20, x23
    add x9, x9, #256, lsl #12
    cmp x9, #512, lsl #12
    b.ls Loverflowed
    cbz x27, Lnot_stack_overflow
    ldr x9, [x27, #WORD_SCRATCH_LIMIT]
    sub x9, x20, x9
    cmp x9, #16, lsl #12
    b.lo Llong_text
    ldr x9, [x27, #WORD_OTHER_SCRATCH_START]
    sub x9, x9, #16, lsl #12
    sub x9, x20, x9
    cmp x9, #16, lsl #12
    b.lo Llong_text
.if FORM == 1
    sub x9, x22, x25
    ldr w10, [x26, #TEXT_SIZE]
    cmp x9, x10
    b.hs Lnot_stack_overflow
.endif
    ldr w9, [x22]
    ldr w10, Lprobe_of_loops
    cmp w9, w10
    b.eq Loverflowed
    and w9, w9, #0xffc003ff
    ldr w10, Lprobe
    cmp w9, w10
    b.ne Lnot_stack_overflow
Loverflowed:
    adr x1, Lstack_overflow
    bl Lput_text
    b Lpanic_done
Llong_text:
    adr x1, Ltext_too_long
    bl Lput_text
    b Lpanic_done
Lnot_stack_overflow:
    adr x1, Lfatal
    bl Lput_text
    mov w0, w19
    bl Lput_decimal
    adr x1, Lat_pc
    bl Lput_text
    mov x0, x22
    bl Lput_hex
.if FORM == 1 && !BSD
    ldrsw x9, [x26, #THREAD_BLOCK]
    add x9, x25, x9
    ldr x9, [x9, #NAMES_LIBRARIES]
    cbz x9, Llibrary_is_named
    stp x19, x20, [sp, #-48]!
    stp x25, x26, [sp, #16]
    str x27, [sp, #32]
    mov x0, x22
    mov x1, x28
    blr x9
    mov x28, x0
    ldr x27, [sp, #32]
    ldp x25, x26, [sp, #16]
    ldp x19, x20, [sp], #48
Llibrary_is_named:
.endif
    adr x1, Lat_address
    bl Lput_text
    mov x0, x20
    bl Lput_hex
    add w19, w19, #128
    b Lfinish
.endif

Lread_varint:
    mov w0, #0
    mov w8, #0
Lvarint_byte:
    ldrb w9, [x1], #1
    and w7, w9, #127
    lsl w7, w7, w8
    orr w0, w0, w7
    add w8, w8, #7
    tbnz w9, #7, Lvarint_byte
    ret

Lput_nth_text:
    cbz w2, Lput_text
Lskip_text:
    ldrb w9, [x1], #1
    cbnz w9, Lskip_text
    sub w2, w2, #1
    b Lput_nth_text
Lput_text:
    ldrb w9, [x1], #1
    cbz w9, Lreturn
    strb w9, [x28], #1
    b Lput_text
Lreturn:
    ret

Lput_decimal:
    sub sp, sp, #16
    add x7, sp, #16
    mov w8, #10
Lnext_digit:
    udiv w9, w0, w8
    msub w2, w9, w8, w0
    add w2, w2, #48
    strb w2, [x7, #-1]!
    mov w0, w9
    cbnz w0, Lnext_digit
    add x8, sp, #16
Lcopy_digit:
    ldrb w9, [x7], #1
    strb w9, [x28], #1
    cmp x7, x8
    b.ne Lcopy_digit
    add sp, sp, #16
    ret

Lput_hex:
    mov w8, #60
Lhex_digit:
    lsr x9, x0, x8
    and w9, w9, #15
    add w2, w9, #48
    add w7, w9, #87
    cmp w9, #10
    csel w9, w2, w7, lo
    strb w9, [x28], #1
    subs w8, w8, #4
    b.pl Lhex_digit
    ret

.p2align 2
Lprobe:
    .long 0xf94003ff
Lprobe_of_loops:
    .long 0xf8706bff
Lnumbers:
.if BSD
    .short 477, 74, 194, 53, 416, 4, 1
.else
    .short 222, 226, 163, 132, 134, 64, 94
.endif
Lsignals_of_linux:
    .byte 4, 5, 7, 8, 11, 0
Lsignals_of_macos:
    .byte 4, 5, 8, 10, 11, 0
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
.p2align 3
.if FORM == 1 && ANDROID
Lnothing_to_run:
    .zero 64
.endif
.if FORM == 2
    b Lon_trap
.p2align 3
.endif
Lparams:
    .long 0
    .long 0
    .long 0
    .long 0
    .long 0
    .long 0
    .long 0
    .long 0
    .quad 0
Lneeds:
    .zero 96
.if FORM != 0
Lthread_slot:
    .quad 0
.endif
Lend:
.p2align 3
.globl _dream_start_sizes
.globl dream_start_sizes
_dream_start_sizes:
dream_start_sizes:
    .long Lend - Lstart
    .long Lend - Lparams
    .long Lsystem - Lstart
    .long Lleave - Lstart
.if FORM != 0
    .long Lattach - Lstart
.endif
.if LINUX && !(FORM == 2 && ANDROID)
    .long Lslot_to_set - Lstart
    .long Lslot_to_read - Lstart
.endif
