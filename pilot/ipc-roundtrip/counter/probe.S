/* Calibrate QEMU's minstret delta across a synchronous exception. */
.option norvc
.section .text
.global _start
_start:
    la t0, handler
    csrw mtvec, t0
    csrr s0, minstret
    nop
    csrr s1, minstret
    sub s1, s1, s0
    csrr s0, minstret
    ecall
.balign 4
handler:
    csrr s2, minstret
    sub s2, s2, s0
    csrr t0, mcause
    li t1, 11
    bne t0, t1, fail
    /* Both deltas are single digits on the calibrated target. */
    li t1, 10
    bgeu s1, t1, fail
    bgeu s2, t1, fail
    li t0, 0x10000000
    addi s1, s1, 48
    sb s1, 0(t0)
    li t1, 32
    sb t1, 0(t0)
    addi s2, s2, 48
    sb s2, 0(t0)
    li t1, 10
    sb t1, 0(t0)
    li t0, 0x100000
    li t1, 0x5555
    sw t1, 0(t0)
2:  j 2b  /* Do not issue a second shutdown while QEMU handles the first. */
fail:
    li t0, 0x100000
    li t1, 0x13333
    sw t1, 0(t0)
1:  j 1b
