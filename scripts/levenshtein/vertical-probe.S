.text
.macro snapshot base
    .set off, 0
    .irp reg, rsp, rax, rbx, rcx, rdx, rsi, rdi, rbp, r8, r9, r10, r11, r12, r13, r14, r15
        movq %\reg, \base+off(%rip)
        .set off, off+8
    .endr
    stmxcsr \base+128(%rip)
    fnstcw \base+132(%rip)
.endm

.globl vertical_probe
.type vertical_probe, @function
vertical_probe:
    # Save the caller flags and align RSP for CALL. RSI is zero or RFLAGS.AC.
    pushfq
    pushfq
    orq %rsi, (%rsp)
    popfq
    pushfq
    popq before+144(%rip)
    snapshot before
    call form_vertical
.Lreturned:
    snapshot after
    # Read the just-popped return slot before PUSHFQ reuses it.
    movq -8(%rsp), %rax
    movq %rax, after+136(%rip)
    leaq .Lreturned(%rip), %rax
    movq %rax, before+136(%rip)
    pushfq
    popq after+144(%rip)
    popfq
    ret
.size vertical_probe, .-vertical_probe
.section .note.GNU-stack,"",@progbits
