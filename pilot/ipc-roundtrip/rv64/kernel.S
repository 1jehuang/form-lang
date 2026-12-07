.option norvc
.option norelax
.text
.global _start
_start:
  la t0, trap
  csrw mtvec, t0
  csrw mie, zero
  csrw mstatus, zero
  # Immutable permissions; only the encoded page addresses switch later.
  li t1, 0x1b1d
  csrw pmpcfg0, t1
  li t1, 123
  la t0, a_data
  sd t1, 0(t0)
  la t0, b_data
  sd t1, 0(t0)
  li a0, 0
  j dispatch

.balign 4
trap:
  # Untrusted gp, sp and all other registers on entry. Never use a user stack.
  la gp, state
  csrr t0, mstatus
  li t1, 0x1800
  and t0, t0, t1
  bnez t0, fail
  csrr t0, mcause
  li t1, 5
  beq t0, t1, denied
  li t1, 7
  beq t0, t1, denied
  li t1, 8
  bne t0, t1, fail
  csrr t2, mepc
  la t1, a_done
  beq t2, t1, done
  ld t0, 0(gp)
  slli t0, t0, 3
  la t1, pcs
  add t1, t1, t0
  addi t2, t2, 4
  sd t2, 0(t1)
  call ipc_send
  j dispatch

denied:
  ld t0, 0(gp)
  beqz t0, 1f
  la t1, b_probe
  la t2, a_data
  j 2f
1:la t1, a_probe
  la t2, b_data
2:csrr t3, mcause
  li t4, 7
  bne t3, t4, 3f
  la t1, a_store
  beqz t0, 4f
  la t1, b_store
4:
  addi t0, t0, 2 # distinct store-fault bits
3:csrr t3, mepc
  bne t3, t1, fail
  csrr t3, mtval
  bne t3, t2, fail
  la t1, faults
  li t2, 1
  sll t2, t2, t0
  ld t3, 0(t1)
  or t3, t3, t2
  sd t3, 0(t1)
  # Test probes explicitly permit all registers except a0 to be clobbered.
  csrr t1, mepc
  addi t1, t1, 4
  csrw mepc, t1
  j scrub

dispatch:
  la gp, state
  ld t0, 0(gp)
  slli t1, t0, 3
  la t2, pcs
  add t2, t2, t1
  ld t1, 0(t2)
  csrw mepc, t1
  # Linker-encoded NAPOT addresses indexed in parallel with the saved PCs.
  ld t1, 16(t2)
  csrw pmpaddr0, t1
  ld t1, 32(t2)
  csrw pmpaddr1, t1
scrub:
  .irp r,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
    li x\r, 0
  .endr
  mret

done:
  ld t0, 0(gp)
  bnez t0, fail
  la t1, faults
  ld t0, 0(t1)
  li t1, 15
  bne t0, t1, fail
  la t0, passed
  li t3, 0x5555
  j report
fail:
  la t0, failed
  li t3, 0x13333
report:
  li t1, 0x10000000
1:lbu t2, 0(t0)
  beqz t2, 2f
  sb t2, 0(t1)
  addi t0, t0, 1
  j 1b
2:li t1, 0x100000
  sw t3, 0(t1)
  j 2b
.section .rodata
passed: .asciz "PASS: 256 echoes; both peer loads/stores denied; owner sentinels intact\n"
failed: .asciz "FAIL\n"
.data
.balign 8
state: .dword 0,0,0
pcs: .dword a_code,b_code
     .dword a_rx,b_rx
     .dword a_rw,b_rw
faults: .dword 0

.macro probe peer, label, store_label
  la t0, \peer
\label: ld t1, 0(t0)
  la t0, \peer
\store_label: sd zero, 0(t0)
.endm
.section .task_a,"ax"
  probe b_data, a_probe, a_store
  li a0, 256 # warm-up rendezvous: B checks its sentinel and probes A
  ecall
  la t0, a_data
  ld t1, 0(t0)
  li t2, 123
  bne t1, t2, a_bad
  li a0, 0
a_loop:
  la t0, a_data
  sd a0, 8(t0)
a_send: ecall
a_return:
  la t0, a_data
  ld t1, 8(t0)
  bne a0, t1, a_bad
  addi a0, a0, 1
  li t1, 256
  bne a0, t1, a_loop
a_done: ecall
a_bad: unimp

.section .task_b,"ax"
  probe a_data, b_probe, b_store
  la t0, b_data
  ld t1, 0(t0)
  li t2, 123
  bne t1, t2, b_bad
b_reply: ecall
  la t0, b_data
  sd a0, 8(t0)
  ld a0, 8(t0)
  j b_reply
b_bad: unimp
