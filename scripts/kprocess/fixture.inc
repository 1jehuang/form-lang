# A and B are related jobs in this fixed fixture, not independent customers.
# A stages one word and yields. The supervisor copies its data page into B.
# B changes its copy, then a single directed 8-byte message goes back to A.
.section .user,"ax"
.globl user_entry
user_entry:
    cmp $A, %r12
    jne child
    movq $41, 256(%r12)
    movq $0, 264(%r12)
    movq $73, 272(%r12)
    int $0x80
    cmpq $41, 256(%r12)
    jne bad
    cmpq $42, 264(%r12)
    jne bad
    cmpq $73, 272(%r12)
    jne bad
    int $0x80                     # wait until the child has exited
    int $0x81
child:
    cmpq $41, 256(%r12)
    jne bad
    incq 256(%r12)
    movq $88, 272(%r12)
    int $0x80
    cmpq $42, 256(%r12)
    jne bad
    int $0x81
bad:
    ud2

.text
# Service calls are serialized with IF clear. Only the fixed trusted aliases
# reach the three Form operations, never a user-supplied memory address.
.macro store id, name, op, value
    mov $\id, %edi
    mov $63, %esi
    mov $\op, %edx
    mov $\value, %ecx
    call store_\name
    cmp $1, %rax
    jne failed
.endm
.macro channel len, extent, credit
    mov $\len, %edi
    mov $\extent, %esi
    mov $8, %edx
    mov $\credit, %ecx
    call send_child
.endm
.macro clone length
    mov $0x111000/8, %edi
    mov $0x107000/8, %esi
    mov $\length, %edx
    mov $0x112000/8, %ecx
    mov $0x108000/8, %r8d
    call clone_arena
.endm
# Slot 1 metadata lives in private supervisor RAM. r0 carries generation.
.set PROC, 0x1b0000
# Separate protected logical mapping ledger. Hardware roots stay static.
.set LEDGER, 0x1c0000
.macro frame op, pid, word, generation, expected
    mov $\pid, %edi
    xor %esi, %esi
    mov $\word, %edx
    mov $\generation, %ecx
    call frame_\op
    cmp $\expected, %rax
    jne failed
.endm
.macro proc op, generation, argument, want
    mov $\generation, %edi
    mov $\argument, %esi
    call proc_\op
    cmp $\want, %rax
    jne failed
.endm
trace:
    mov 8+120(%rsp), %rax
    sub $8, %rsp
    cmp $128, %rax
    je transfer
    cmp $129, %rax
    jne failed
    cmp $jobA, %rbx
    jne child_exit
    proc reap, 1, 0, 0             # obsolete generation
    proc reap, 2, 0, 1
    cmpq $42, PROC+61*8
    jne failed
    proc reap, 2, 0, 0             # cannot reap twice
    frame child, 1, 65, 0, 0       # retired mapping epoch
    frame child, 1, 65, 1, 1
    frame drop, 1, 65, 0, 0        # stale revoke leaves new grant live
    cmpq $65, LEDGER+12*8
    jne failed
    frame drop, 1, 65, 1, 1
    cmpq $64, LEDGER+8*8           # parent unchanged by child reuse
    jne failed
    proc stage, 2, 0, 3
    proc finish, 2, 136, 0         # old handle cannot publish reused slot
    proc finish, 3, 135, 0         # abandon the incomplete stage
    proc ready, 0, 0, 0
    store 0, parent, 0, 0
    cmp $41, %rdx
    jne failed
    mov $'A', %al
    jmp report
child_exit:
    frame drop, 1, 65, 0, 1
    cmpq $0, LEDGER+12*8
    jne failed
    store 1, child, 0, 0
    cmp $42, %rdx
    jne failed
    mov %rdx, %rsi
    mov $2, %edi
    call proc_exit
    cmp $1, %rax
    jne failed
    proc ready, 0, 0, 0
    mov $'B', %al
    jmp report
transfer:
    cmp $jobA, %rbx
    jne reply
    cmpq $0, jobB
    je spawn
    proc reap, 2, 0, 0             # wait is nonblocking while live
    proc ready, 0, 0, 1
    mov $'W', %al
    jmp report
spawn:
    # The process table and parent context are separate from the user page.
    mov $PROC, %edi
    mov $168, %ecx
    xor %eax, %eax
    rep stosq
    mov $LEDGER, %edi
    mov $80, %ecx
    rep stosq
    frame parent, 0, 64, 0, 1
    frame child, 1, 64, 0, 0       # cannot double-issue the parent's word
    frame child, 1, 72, 0, 0       # out of the tenant's partition
    frame child, 0, 65, 0, 0       # forged PID
    mov dataA+256, %rax
    mov %rax, PROC+128*8
    proc stage, 0, 0, 1
    proc ready, 0, 0, 0
    proc finish, 1, 135, 0         # invalid parent span: discard, no publication
    proc ready, 0, 0, 0
    proc stage, 1, 0, 2
    store 0, parent, 1, 41
    # An oversized clone must not even write the first child word.
    clone 513
    test %rax, %rax
    jne failed
    cmpq $B+128, dataB
    jne failed
    clone 512
    cmp $1, %rax
    jne failed
    cmpq $41, dataB+256
    jne failed
    frame child, 1, 65, 0, 1
    proc finish, 2, 136, 1
    cmpq $41, PROC+144*8           # cloned supervisor context
    jne failed
    proc ready, 0, 0, 1
    movq $jobB, jobB             # publish only after successful clone
    mov $'F', %al
    jmp report
reply:
    # Wrong identity, undersized receive credit and mismatched lengths.
    xor %edi, %edi
    mov $63, %esi
    mov $1, %edx
    mov $99, %ecx
    call store_child
    test %rax, %rax
    jne failed
    store 1, child, 1, 42
    channel 8, 8, 7
    test %rax, %rax
    jne failed
    channel 8, 7, 8
    test %rax, %rax
    jne failed
    cmpq $0, dataA+264
    jne failed
    channel 8, 8, 8
    cmp $8, %rax
    jne failed
    mov $'P', %al
report:
    # Only emit process events through the bounded Form COM1 driver. A
    # timeout must not fall back to an unbounded UART loop or claim success.
    movzbl %al, %edi
    mov $65536, %esi
    call form_com1
    cmp $1, %rax
    jne timeout
    mov $10, %edi
    mov $65536, %esi
    call form_com1
    cmp $1, %rax
    jne timeout
    add $8, %rsp
    ret
timeout:
    mov $0x11, %eax
    mov $0xf4, %edx
    out %eax, %dx
    hlt
form_com1:
    .incbin "tx.bin"
