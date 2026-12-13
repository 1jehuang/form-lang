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
trace:
    mov 8+120(%rsp), %rax
    sub $8, %rsp
    cmp $128, %rax
    je transfer
    cmp $129, %rax
    jne failed
    cmp $jobA, %rbx
    jne child_exit
    store 0, parent, 0, 0
    cmp $41, %rdx
    jne failed
    mov $'A', %al
    jmp report
child_exit:
    store 1, child, 0, 0
    cmp $42, %rdx
    jne failed
    mov $'B', %al
    jmp report
transfer:
    cmp $jobA, %rbx
    jne reply
    cmpq $0, jobB
    jne failed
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
    call putc
    mov $10, %al
    call putc
    add $8, %rsp
    ret
